// Loads the verifier (built from shell/verifier-wasm with `npm run wasm` into public/wasm/verify).
// It accepts the programs and environments of shell/verifier/release, compiled into it.

/** A published declaration (`Entry` in shell/verifier/src/show.rs). */
export interface Entry {
  name: string;
  /** The numbers after † of all names that it defines. */
  numbers: number[];
  /** Every term in full. */
  text: string;
  /** In usual notation; null if a term is too large for it. */
  usual: string | null;
}

/** What an accepted receipt shows (`Accepted` in shell/verifier/src/check.rs). */
export interface Accepted {
  report: string;
  claims: Entry[];
  meaning: Entry[];
  rests_on: string[][];
  proofs: Entry[];
  decisions: Entry[];
  theirs: Entry[];
}

export type VerifyResult = { valid: true; shown: Accepted } | { valid: false; reason: string };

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

export async function verify(file: Uint8Array): Promise<VerifyResult> {
  const mod = await load();
  try {
    return { valid: true, shown: JSON.parse(mod.check(file)) };
  } catch (e) {
    return { valid: false, reason: e instanceof Error ? e.message : String(e) };
  }
}
