// Loads the verifier (built from shell/verifier-wasm with `npm run wasm` into public/wasm/verify).
// It accepts the programs and environments of shell/verifier/release, compiled into it.

export interface VerifyResult {
  valid: boolean;
  /** What the receipt shows; or why it is refused. */
  report: string;
}

let cached: Promise<any> | null = null;

function load(): Promise<any> {
  cached ??= (async () => {
    // The module does not exist until `npm run wasm` runs: the bundler must not look for it.
    // Resolved against the page, so the site works under any base path.
    const path = new URL("wasm/verify/margin_verifier_wasm.js", document.baseURI).href;
    try {
      const mod = await import(/* @vite-ignore */ path);
      await mod.default();
      return mod;
    } catch {
      cached = null;
      throw new Error("The verifier could not be loaded. Reload the page and try again.");
    }
  })();
  return cached;
}

export async function verify(receipt: Uint8Array, published: Uint8Array): Promise<VerifyResult> {
  const mod = await load();
  try {
    return { valid: true, report: mod.check(receipt, published) };
  } catch (e) {
    return { valid: false, report: e instanceof Error ? e.message : String(e) };
  }
}
