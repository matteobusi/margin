import { docPage, dropZone, h } from "../dom";
import { resultView } from "../result";
import { verify } from "../verifier";

export function renderVerify(root: HTMLElement) {
  const files: { receipt?: Uint8Array; published?: Uint8Array } = {};
  const chosen = h("p", { class: "note" });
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
    dropZone("Drop the two files here: receipt.bin and published.bin. Or click to choose them.", { multiple: true }, async (given) => {
      out.replaceChildren();
      for (const f of given) {
        if (f.name.endsWith(".receipt")) {
          out.replaceChildren(h("p", { class: "status bad" },
            "This is a receipt of version 0.0.9 or earlier. Those versions have a known flaw: do not rely on it."));
          return;
        }
        const kind = f.name.includes("published") ? "published" : "receipt";
        files[kind] = new Uint8Array(await f.arrayBuffer());
      }
      const { receipt, published } = files;
      if (!receipt || !published) {
        chosen.textContent = receipt ? "Add published.bin as well." : "Add receipt.bin as well.";
        return;
      }
      chosen.textContent = "Checking…";
      try {
        out.replaceChildren(resultView(await verify(receipt, published)));
      } catch (e) {
        out.replaceChildren(h("p", { class: "status bad" }, String(e instanceof Error ? e.message : e)));
      }
      chosen.textContent = "";
      delete files.receipt;
      delete files.published;
    }),
    chosen,
    out,

    h("h2", {}, "What “accepted” means"),
    h("p", {},
      "The kernel named in the result accepted a proof of each statement shown, over the Lean library shown, with only " +
      "the axioms shown. The owner of the key shown approved it."),

    h("h2", {}, "Reading the statements"),
    h("p", {},
      "Statements are shown as the kernel sees them. Bound variables are ", c("x0"), ", ", c("x1"), ", … and notation is " +
      "unfolded, so ", c("LE.le … a b"), " means ", c("a ≤ b"), "."),
    h("p", {},
      "A name with † is the owner’s own, and its definition is shown too. Compare the numbers after †, as two names can " +
      "look alike. All other names are Lean’s."),

    h("h2", {}, "On your own computer"),
    h("p", {},
      "Here you also trust this website. To avoid that, use ", c("margin verify"), ", or compute everything yourself: see ",
      h("a", { href: "https://github.com/matteobusi/margin/blob/main/shell/demo/README.md" }, "how to check a receipt"), "."),
  );
}
