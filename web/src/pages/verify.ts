import { docPage, dropZone, h } from "../dom";
import { resultView } from "../result";
import { verifyPublished } from "../verifier";

export function renderVerify(root: HTMLElement) {
  let receipt: { name: string; bytes: Uint8Array } | null = null;
  let claim: { name: string; text: string } | null = null;
  const chosen = h("p", { class: "note" });
  const out = h("div", { "aria-live": "polite" });
  const c = (s: string) => h("code", {}, s);

  const run = async () => {
    chosen.textContent = [receipt && `Receipt: ${receipt.name}`, claim && `Authorship claim: ${claim.name}`]
      .filter(Boolean).join(" · ");
    if (!receipt) {
      out.replaceChildren(h("p", { class: "note" }, "Add the receipt as well."));
      return;
    }
    out.replaceChildren(h("p", { class: "note" }, "Checking…"));
    try {
      out.replaceChildren(resultView(await verifyPublished(receipt.bytes, claim?.text)));
    } catch (e) {
      out.replaceChildren(h("p", { class: "status bad" }, String(e instanceof Error ? e.message : e)));
    }
  };

  docPage(root, {
    title: "Verify a receipt",
    lede: "Check a receipt in this browser. Nothing is uploaded, and you do not need Lean.",
    note: {
      label: "No receipt at hand?",
      body: [h("a", { href: "#/examples" }, "Try an example receipt"), "."],
    },
  }).append(
    dropZone("Drop a receipt here, with its authorship claim (.json) if it has one. Or click to choose files.", { multiple: true }, async (files) => {
      for (const f of files) {
        if (f.name.endsWith(".json")) claim = { name: f.name, text: await f.text() };
        else receipt = { name: f.name, bytes: new Uint8Array(await f.arrayBuffer()) };
      }
      run();
    }),
    chosen,
    out,

    h("h2", {}, "What a valid receipt shows"),
    h("p", {},
      "A published checker (", h("a", { href: "checkers.json" }, "checkers.json"), ") accepted proofs of the listed " +
      "theorems over a published version of Lean or Mathlib (", h("a", { href: "envs.json" }, "envs.json"),
      "), using only the listed axioms. Both lists come from this site and its source code, never from the prover."),

    h("h2", {}, "Reading the statements"),
    h("p", {},
      "Statements are printed as the kernel sees them. Bound variables are named x0, x1, … and notation is " +
      "unfolded, so ", c("LE.le … a b"), " means ", c("a ≤ b"), "."),
    h("p", {},
      "To confirm that the receipt proves exactly the statement you have in mind, write it in your own .lean file " +
      "with ", c("sorry"), " and compare with ", c("margin match"), ". ",
      h("a", { href: "#/about" }, "Read the trust model"), "."),

    h("h2", {}, "Authorship"),
    h("p", {},
      "An owner key is a pseudonym. A valid authorship claim shows that whoever signed it holds that key. It says " +
      "who they are only if they have published the key somewhere tied to their name."),
  );
}
