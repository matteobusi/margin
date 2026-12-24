import { docPage, dropZone, h } from "../dom";
import { resultView } from "../result";
import { verify } from "../verifier";

export function renderVerify(root: HTMLElement) {
  const out = h("div", { "aria-live": "polite" });
  const c = (s: string) => h("code", {}, s);

  docPage(root, {
    title: "Verify a receipt",
    lede: "Check a receipt in this browser. Nothing is uploaded, and you do not need Lean.",
    note: {
      label: "No receipt at hand?",
      body: [h("a", { href: "#/examples" }, "Try an example receipt"), "."],
    },
  }).append(
    dropZone("Drop a receipt here, a file .margin. Or click to choose it.", { accept: ".margin" }, async ([file]) => {
      if (!file) return;
      out.replaceChildren(h("p", { class: "note" }, "Checking…"));
      try {
        out.replaceChildren(resultView(await verify(new Uint8Array(await file.arrayBuffer()))));
      } catch (e) {
        out.replaceChildren(h("p", { class: "status bad" }, String(e instanceof Error ? e.message : e)));
      }
    }),
    out,

    h("h2", {}, "What “accepted” means"),
    h("p", {},
      "The kernel that the result names accepted a proof of each statement shown, over the library that it names, with only " +
      "the axioms shown. The holder of the owner’s key approved it."),

    h("h2", {}, "Reading the statements"),
    h("p", {},
      "Statements are in Lean’s usual notation, with ", c("x0"), ", ", c("x1"), ", … for the bound variables. What a symbol " +
      "means can depend on the owner’s definitions, so a line below each statement says what it stands for: ",
      c("+ is HAdd.hAdd with instHAdd ℕ instAddNat"), ". “Show everything in full” writes each term as the kernel sees it."),
    h("p", {},
      "A name with † is the owner’s own, and its definition is shown too. Compare the numbers after †, as two names can " +
      "look alike. All other names are of the library that the result names."),

    h("h2", {}, "On your own computer"),
    h("p", {},
      "Here you also trust this website. To avoid that, use ", c("margin verify"), ", or compute everything yourself: see ",
      h("a", { href: "https://github.com/matteobusi/margin/blob/main/shell/demo/README.md" }, "how to check a receipt"), "."),
  );
}
