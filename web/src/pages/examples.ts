import { docPage, h, withCode } from "../dom";
import { resultView } from "../result";
import { verify } from "../verifier";

interface Example {
  title: string;
  description: string;
  /** The directory with `receipt.bin` and `published.bin`. */
  dir: string;
  source: string;
}

export function renderExamples(root: HTMLElement) {
  const list = h("div", {}, h("p", { class: "note" }, "Loading…"));
  docPage(root, {
    title: "Example receipts",
    lede: "Verify one here, or download its two files.",
  }).append(list);
  fetch("examples/index.json", { cache: "no-store" })
    .then((r) => r.json())
    .then((items: Example[]) => list.replaceChildren(...items.map(example)))
    .catch(() => list.replaceChildren(h("p", { class: "note" }, "Could not load the examples.")));
}

function example(ex: Example) {
  const out = h("div", { "aria-live": "polite" });
  const button = h("button", { class: "link", type: "button" }, "Verify it here");
  const file = (n: string) => `examples/${ex.dir}/${n}`;
  button.addEventListener("click", async () => {
    button.setAttribute("disabled", "");
    out.replaceChildren(h("p", { class: "note" }, "Checking…"));
    try {
      const bytes = (n: string) => fetch(file(n)).then((r) => r.arrayBuffer()).then((b) => new Uint8Array(b));
      const [receipt, published] = await Promise.all([bytes("receipt.bin"), bytes("published.bin")]);
      out.replaceChildren(resultView(await verify(receipt, published)));
    } catch (e) {
      out.replaceChildren(h("p", { class: "status bad" }, String(e instanceof Error ? e.message : e)));
    } finally {
      button.removeAttribute("disabled");
    }
  });
  return h("section", { class: "example" },
    h("h2", {}, ...withCode(ex.title)),
    h("p", {}, ...withCode(ex.description)),
    h("p", { class: "actions small" },
      button,
      h("a", { href: file("receipt.bin"), download: "" }, "receipt.bin"),
      h("a", { href: file("published.bin"), download: "" }, "published.bin"),
      h("a", { href: ex.source }, "Lean source")),
    out,
  );
}
