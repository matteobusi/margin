import { docPage, h } from "../dom";

export function renderAbout(root: HTMLElement) {
  const c = (s: string) => h("code", {}, s);
  docPage(root, {
    title: "Trust model",
    lede: "What a receipt contains, what it hides, and what a verifier has to trust.",
    note: {
      label: "Trusted lists",
      body: ["Take checker IDs and environment roots from the published lists, or rebuild them. Never take them from the prover."],
    },
  }).append(
    h("h2", {}, "How a receipt is made"),
    h("p", {},
      "On the prover’s computer, Lean compiles the project and its exporter writes out the kernel declarations " +
      "of the chosen theorems. A Lean kernel type checker, nanoda, checks them inside the RISC Zero virtual machine."),
    h("p", {},
      "The checker rejects ", c("sorry"), ", ", c("native_decide"), " and every axiom except ", c("propext"), ", ",
      c("Quot.sound"), " and ", c("Classical.choice"), ". The virtual machine then produces a STARK proof that " +
      "this exact program ran and accepted. That proof is the receipt, about 220 KB."),

    h("h2", {}, "What the receipt shows"),
    h("ul", {},
      h("li", {}, "The statements of the theorems it covers."),
      h("li", {}, "The definitions those statements use. Without them, a statement could mean anything."),
      h("li", {}, "The axioms used, the Lean or Mathlib version as a hash (the environment root), and the prover’s public key if they set one."),
    ),
    h("p", {}, "Proofs, lemmas and auxiliary definitions that the statements do not mention stay hidden."),

    h("h2", {}, "Checking the statement"),
    h("p", {},
      "Write the statement you care about in your own .lean file, with ", c("sorry"), " as the proof, and run ",
      c("margin match"), " with the receipt. A match means the receipt proves exactly your statement, with exactly " +
      "your definitions, over the official library."),
    h("p", {}, "Kernel terms are compared byte for byte, so names of bound variables and notation play no role."),

    h("h2", { id: "trust" }, "What you have to trust"),
    h("ul", {},
      h("li", {}, "The checker named by the receipt’s checker ID (its RISC Zero image ID). It is open source and " +
        "builds reproducibly, but it is not formally verified."),
      h("li", {}, "The soundness of RISC Zero’s proof system."),
      h("li", {}, "The environment root: the library declarations and the axioms each one uses. Anyone can recompute it from the official release."),
      h("li", {}, "That the formal statement means what you think it means. That is why it is public."),
    ),
    h("p", {}, "You do not have to trust the prover, this website or the Lean elaborator."),

    h("h2", {}, "Where receipts help"),
    h("p", {},
      "A reviewer can check the receipt attached to a paper instead of rebuilding the formalization. For a large " +
      "Mathlib project, a rebuild takes hours and tens of gigabytes of memory."),
    h("p", {},
      "A receipt can also show that a proof existed at a given time without revealing it, like the sealed envelopes (",
      h("em", {}, "plis cachetés"), ") that mathematicians deposit with an academy. You can later sign a claim that you wrote it."),

    h("h2", {}, "Status"),
    h("p", {},
      "Margin is pre-alpha. The kernel inside the virtual machine is not formally verified, and proving takes from " +
      "minutes to about an hour per theorem on a CPU. Use it for experiments and evaluation."),

    h("h2", {}, "Related work"),
    h("p", {},
      "zkPi (Laufer, Ozdemir and Boneh, CCS 2024) builds a dedicated zkSNARK for Lean proofs. Margin instead runs " +
      "a complete kernel inside a general-purpose virtual machine, with transparent STARKs and no trusted setup. " +
      "More in the ", h("a", { href: "https://github.com/matteobusi/margin/blob/main/docs/security.md" }, "security notes"), "."),
  );
}
