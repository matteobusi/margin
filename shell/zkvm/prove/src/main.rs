//! `margin-prove GUEST INPUT RECEIPT [DEPENDENCY…]`: prove the run of the guest in file `GUEST` on
//! `INPUT`, given the receipts of its dependencies, and write its receipt.
use risc0_zkvm::Receipt;
use std::time::Instant;

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [guest, input, out, deps @ ..] = &args[..] else {
        return Err("usage: margin-prove GUEST INPUT RECEIPT [DEPENDENCY…]".into());
    };
    let read = |f: &String| std::fs::read(f).map_err(|e| format!("{f}: {e}"));
    let deps = deps.iter().map(|f| bincode::deserialize::<Receipt>(&read(f)?).map_err(|e| format!("{f}: {e}")));
    let (guest, input, deps) = (read(guest)?, read(input)?, deps.collect::<Result<Vec<_>, _>>()?);
    let image = risc0_binfmt::compute_image_id(&guest).map_err(|e| e.to_string())?;
    println!("image {image}");
    let start = Instant::now();
    let receipt = margin_prove::prove(&guest, &input, &deps)?;
    println!("proved in {:.1} s", start.elapsed().as_secs_f64());
    receipt.verify(image).map_err(|e| format!("the receipt does not verify: {e}"))?;
    let bytes = bincode::serialize(&receipt).map_err(|e| e.to_string())?;
    std::fs::write(out, &bytes).map_err(|e| format!("{out}: {e}"))?;
    println!("verified; {} bytes written to {out}", bytes.len());
    Ok(())
}
