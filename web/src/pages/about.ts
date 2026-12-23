import { docPage, h } from "../dom";

const repo = "https://github.com/matteobusi/margin/blob/main";

export function renderAbout(root: HTMLElement) {
  const c = (s: string) => h("code", {}, s);
  const a = (path: string, text: string) => h("a", { href: `${repo}/${path}` }, text);
  docPage(root, {
    title: "Trust model",
    lede: "What a receipt guarantees, what it hides, and what you have to trust.",
    note: { label: "Research preview", body: ["No external expert has audited Margin yet."] },
  }).append(
    h("h2", {}, "How a receipt is made"),
    h("p", {},
      "On the prover’s computer, Lean builds the project and exports the theorem, with all that it needs. A Lean kernel, " +
      "nanoda, checks it inside RISC Zero’s virtual machine. The machine gives a proof that this very program ran and " +
      "accepted: the receipt, about 220 KB for any theorem."),

    h("h2", {}, "What is guaranteed"),
    h("p", {}, "If a verifier accepts a receipt:"),
    h("ul", {},
      h("li", {}, h("strong", {}, "Soundness. "), "Each statement shown was checked by each kernel that the receipt lists."),
      h("li", {}, h("strong", {}, "Truth. "), "If one of these kernels is sound and the library is true, the statements are true."),
      h("li", {}, h("strong", {}, "Approval. "), "The owner approved it, and every owner whose work it uses is named."),
      h("li", {}, h("strong", {}, "Zero knowledge. "), "It shows nothing of the proofs beyond what it lists."),
    ),
    h("p", {},
      "These four are theorems, in Lean, about a model of the protocol with an attacker in it. The Rust code that decides what " +
      "to accept is translated to Lean and proved to follow that model. ", a("model/README.md", "Read the model"), "."),

    h("h2", { id: "trust" }, "What you have to trust"),
    h("ul", {},
      h("li", {}, "RISC Zero’s proof system and its verifier; SHA-256; ML-DSA."),
      h("li", {}, "The kernel, nanoda: its published version, with a change only to how it reads its input."),
      h("li", {}, "Margin’s code around the proved part. It is small and tested, but not proved: ",
        a("shell/README.md", "the list, line by line"), "."),
      h("li", {}, "The Rust compiler, and the translation from Rust to Lean (Aeneas)."),
      h("li", {}, "The entries of this release: which programs are Margin’s, and which environments are Lean’s own library. ",
        "Lean’s kernel checked each of these again."),
      h("li", {}, "Your reading of the statement."),
    ),
    h("p", {}, "You do not have to trust the prover, their computer, or the machine that made the proof."),

    h("h2", {}, "How to trust less"),
    h("p", {},
      "On this website you also trust the website. With ", c("margin verify"), " you do not. And you can compute the entries of the release ",
      "yourself: build the program from its source, let Lean check its library again, and compare. It takes two commands, and " +
      "from some minutes to an hour. ", a("shell/demo/README.md", "How to do it"), "."),

    h("h2", {}, "Earlier versions"),
    h("p", {},
      "Do not rely on receipts of versions 0.0.1 to 0.0.9. In the last of them, a dishonest prover could replace a definition that Lean’s library " +
      "uses, and so show a false statement as proved. The new code excludes this: the model covers it."),

    h("h2", {}, "Related work"),
    h("p", {},
      "zkPi (Laufer, Ozdemir and Boneh, CCS 2024) builds a dedicated zkSNARK for Lean proofs. Margin instead runs " +
      "a complete kernel in a general virtual machine, with no trusted setup."),
  );
}
