//! A receipt as one file, `NAME.margin`: a first line, the length of RISC Zero's receipt (8 bytes, low first), that
//! receipt (`bincode`), and what the owner publishes (`Published`, `postcard`). Nothing here is
//! trusted: `check` checks both parts.
const FIRST: &[u8] = b"margin receipt 1\n";

pub fn join(receipt: &[u8], published: &[u8]) -> Vec<u8> {
    [FIRST, &(receipt.len() as u64).to_le_bytes(), receipt, published].concat()
}

/// The receipt, and what is published.
pub fn split(file: &[u8]) -> Result<(&[u8], &[u8]), String> {
    let other = "this is not a receipt of this version of Margin (a file .margin)";
    let rest = file.strip_prefix(FIRST).ok_or(other)?;
    let (n, rest) = rest.split_first_chunk().ok_or("the file is cut short")?;
    let n = usize::try_from(u64::from_le_bytes(*n)).unwrap_or(usize::MAX);
    rest.split_at_checked(n).ok_or_else(|| "the file is cut short".into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parts() {
        let f = join(b"abc", b"de");
        assert_eq!(split(&f), Ok((&b"abc"[..], &b"de"[..])));
        assert!((0..FIRST.len() + 8 + 3).all(|n| split(&f[..n]).is_err()));
        assert!(split(b"another file").is_err());
        assert!(split(&[FIRST, &[0xff; 8], b"abc"].concat()).is_err());
    }
}
