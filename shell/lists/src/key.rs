//! The secret list key: the 32-byte seed of an ML-DSA-87 key, in hexadecimal; or a private key in
//! PEM, as OpenSSL writes it (RFC 9881).

/// Before the seed: a private key that is only its seed; or the seed and the expanded key.
const SEED: &str = "3034020100300b060960864801650304031304228020";
const BOTH: &str = "3082135e020100300b06096086480165030403130482134a308213460420";

/// The seed of the key. The errors never show a part of the file.
pub fn seed(file: &str) -> Result<[u8; 32], String> {
    let file = file.trim();
    if file.len() == 64 && file.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')) {
        return Ok(std::array::from_fn(|i| u8::from_str_radix(&file[2 * i..][..2], 16).expect("two digits")));
    }
    let body = file.strip_prefix("-----BEGIN PRIVATE KEY-----");
    let body = body.and_then(|s| s.strip_suffix("-----END PRIVATE KEY-----"));
    let body = body.ok_or("the key file is not a private key: 64 hexadecimal digits, or PEM (`BEGIN PRIVATE KEY`)")?;
    let der = base64(body).ok_or("the key file is not base64")?;
    let hex = crate::hex(&der);
    let seed = [(SEED, 54), (BOTH, 4962)].iter().find_map(|(start, len)| {
        (der.len() == *len && hex.starts_with(start)).then(|| &der[start.len() / 2..][..32])
    });
    let seed = seed.ok_or("the key file is not an ML-DSA-87 private key with its seed")?;
    Ok(seed.try_into().expect("32 bytes"))
}

fn base64(s: &str) -> Option<Vec<u8>> {
    const DIGITS: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let s: Vec<u8> = s.bytes().filter(|c| !c.is_ascii_whitespace()).collect();
    let end = s.iter().position(|c| *c == b'=').unwrap_or(s.len());
    if s.len() % 4 != 0 || s.len() - end > 2 || s[end..].iter().any(|c| *c != b'=') {
        return None;
    }
    let (mut out, mut bits, mut n) = (Vec::new(), 0u32, 0);
    for c in &s[..end] {
        bits = bits << 6 | DIGITS.iter().position(|d| d == c)? as u32;
        n += 6;
        if n >= 8 {
            n -= 8;
            out.push((bits >> n) as u8);
            bits &= (1 << n) - 1;
        }
    }
    Some(out)
}

#[cfg(test)]
fn encode(der: &[u8]) -> String {
    let digits = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    for c in der.chunks(3) {
        let n = c.iter().fold(0u32, |n, b| n << 8 | u32::from(*b)) << (8 * (3 - c.len()));
        out.extend((0..4).map(|i| if i > c.len() { '=' } else { digits[(n >> (18 - 6 * i)) as usize & 63] as char }));
    }
    let lines: Vec<_> = out.as_bytes().chunks(64).map(|l| std::str::from_utf8(l).unwrap()).collect();
    format!("-----BEGIN PRIVATE KEY-----\n{}\n-----END PRIVATE KEY-----\n", lines.join("\n"))
}

#[cfg(test)]
fn unhex(h: &str) -> Vec<u8> {
    (0..h.len() / 2).map(|i| u8::from_str_radix(&h[2 * i..][..2], 16).unwrap()).collect()
}

/// The key file of a seed.
#[cfg(test)]
pub fn pem(secret: &[u8; 32]) -> String {
    encode(&[unhex(SEED), secret.to_vec()].concat())
}

#[test]
fn keys() {
    let secret: [u8; 32] = std::array::from_fn(|i| i as u8);
    let long = [unhex(BOTH), secret.to_vec(), unhex("04821320"), vec![7; 4896]].concat();
    assert_eq!(seed(&pem(&secret)), Ok(secret));
    assert_eq!(seed(&encode(&long)), Ok(secret));
    let hex = crate::hex(&secret) + "\n";
    assert_eq!(seed(&hex), Ok(secret));
    assert!(seed(&hex[1..]).is_err());
    assert!(seed(&hex.replace('0', "g")).is_err());
    assert!(seed(&encode(&long[1..])).is_err());
    assert!(seed(&pem(&secret).replace("PRIVATE", "PUBLIC")).unwrap_err().contains("not a private key"));
}
