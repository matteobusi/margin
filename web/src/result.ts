import { h } from "./dom";
import type { Accepted, Entry, VerifyResult } from "./verifier";

/** An owner's name with its number, as `show.rs` writes it: `Foo.bar†12`, `«a b»†3`. */
const OWN = /((?:«[^»]*»|[^\s()[\]{},«»†¬↑-])+†(\d+))/;

/** The published declarations, in usual notation or in full, each with links to those that it mentions. */
function declarations(shown: Accepted, full: boolean): HTMLElement {
  const written = (e: Entry) => (full ? e.text : e.usual ?? e.text);
  const root = h("div", { class: "decls" });
  const all = [shown.claims, shown.meaning, shown.proofs, shown.decisions, shown.theirs].flat();
  const text = new Map<number, string>();
  const place = new Map<number, HTMLElement>();
  for (const e of all) for (const n of e.numbers) text.set(n, written(e));

  const go = (n: number) => {
    const to = place.get(n);
    if (!to) return;
    for (let up: HTMLElement | null = to; up && up !== root; up = up.parentElement) {
      if (up instanceof HTMLDetailsElement) up.open = true;
    }
    to.scrollIntoView({ block: "center" });
    to.focus({ preventScroll: true });
  };
  const linked = (s: string): (Node | string)[] => {
    const parts = s.split(OWN);
    const out: (Node | string)[] = [];
    for (let i = 0; i < parts.length; i += 3) {
      out.push(parts[i]);
      if (i + 1 >= parts.length) break;
      const n = Number(parts[i + 2]);
      const link = h("a", { href: "#", title: (text.get(n) ?? "").slice(0, 700) }, parts[i + 1]);
      link.addEventListener("click", (e) => {
        e.preventDefault();
        go(n);
      });
      out.push(link);
    }
    return out;
  };
  const entry = (e: Entry, on: string[] = []) => {
    const el = h("pre", { class: "output decl", tabindex: "-1" }, ...linked(written(e)));
    if (on.length) el.append("\n  rests on: ", ...linked(on.join(", ")));
    for (const n of e.numbers) place.set(n, el);
    return el;
  };
  const group = (what: string, why: string, l: Entry[]) => {
    if (l.length) root.append(h("details", {}, h("summary", {}, `${what} (${l.length})`), h("p", { class: "small" }, why), ...l.map((e) => entry(e))));
  };

  root.append(h("h3", {}, shown.claims.length === 1 ? "What is proved" : `What is proved (${shown.claims.length})`));
  const several = shown.claims.length > 1;
  root.append(...shown.claims.map((e, i) => entry(e, several ? shown.rests_on[i] : [])));
  if (shown.meaning.length) {
    root.append(h("h3", {}, `The owner’s definitions that it rests on (${shown.meaning.length})`), ...shown.meaning.map((e) => entry(e)));
  }
  if (shown.proofs.length + shown.decisions.length + shown.theirs.length) {
    root.append(h("h3", {}, "Published too, but cannot change what is said above"));
    group("Theorems used in the definitions", "The kernel checked them, and all proofs of a statement are equal.", shown.proofs);
    group("Ways to decide a statement", "Lean’s “Decidable”: all of them are equal for a statement.", shown.decisions);
    group("What only these mention", "Nothing above mentions them.", shown.theirs);
  }
  return root;
}

/** Render a verification result: the verdict, and what the receipt shows. */
export function resultView(r: VerifyResult): HTMLElement {
  if (!r.valid) {
    return h("div", { class: "result bad" },
      h("p", { class: "verdict" }, "Refused."),
      h("p", { class: "small" }, "Do not trust what this file claims. The verifier’s reason is below."),
      h("pre", { class: "output" }, r.reason));
  }
  const legend = h("p", { class: "small" });
  const decls = h("div", {});
  const show = (full: boolean) => {
    const other = h("button", { class: "link", type: "button" }, full ? "Show usual notation" : "Show everything in full");
    other.addEventListener("click", () => show(!full));
    legend.replaceChildren(
      "Names with † are the owner’s: click one to see its definition. x0, x1, … are bound variables. ",
      full
        ? "Every term is in full; s1, s2, … are repeated parts of a term, written once below it. "
        : "The notation is Lean’s. It leaves out types that the rest determines; the lines below a statement say what each symbol stands for. ",
      other);
    decls.replaceChildren(declarations(r.shown, full));
  };
  show(false);
  return h("div", { class: "result ok" },
    h("p", { class: "verdict" }, "Accepted."),
    h("p", { class: "small" },
      "The kernel accepted proofs of the statements below. The proofs are not in the file."),
    h("details", {}, h("summary", {}, "Which library, which kernel, and whose key"), h("pre", { class: "output" }, r.shown.report)),
    legend,
    decls);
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
