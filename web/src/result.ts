import { h } from "./dom";
import type { VerifyResult } from "./verifier";

/** Render a verification result: the verdict, and what the receipt shows. */
export function resultView(r: VerifyResult): HTMLElement {
  return h("div", { class: `result ${r.valid ? "ok" : "bad"}` },
    h("p", { class: "verdict" }, r.valid ? "Accepted." : "Refused."),
    h("p", { class: "small" }, r.valid
      ? "The kernel accepted proofs of the statements below, over the environment below. The proofs are not in the files."
      : "Do not trust what these files claim. The verifier’s reason is below."),
    h("pre", { class: "output" }, r.report));
}

/** A shell command with a copy link. The link copies whatever the block shows. */
export function commandBlock(text: string): HTMLElement {
  const code = h("code", {}, text);
  const btn = h("button", { class: "copy", type: "button" }, "copy");
  btn.addEventListener("click", async () => {
    try {
      await navigator.clipboard.writeText((code.textContent ?? "").replace(/\\\n\s*/g, ""));
      btn.textContent = "copied";
    } catch {
      btn.textContent = "select to copy";
    }
    setTimeout(() => (btn.textContent = "copy"), 1500);
  });
  return h("div", { class: "cmd-wrap" }, h("pre", { class: "cmd" }, code), btn);
}

/** Update the text of a command block created by commandBlock. */
export function setCommand(block: HTMLElement, text: string) {
  block.querySelector("code")!.textContent = text;
}
