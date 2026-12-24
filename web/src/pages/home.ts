import { h, withCode } from "../dom";

/** Paragraphs with `code`; an element is taken as it is. */
function faq(question: string, ...answer: (string | HTMLElement)[]) {
  return h("details", {}, h("summary", {}, question),
    ...answer.map((a) => (typeof a === "string" ? h("p", {}, ...withCode(a)) : a)));
}

const link = (href: string, text: string) => h("a", { href }, text);
const repo = "https://github.com/matteobusi/margin";
const item = (what: string, is: string) => h("li", {}, h("strong", {}, `${what}: `), is);

export function renderHome(root: HTMLElement) {
  root.append(
    h("section", { class: "intro", "aria-labelledby": "headline" },
      h("div", {},
        h("h1", { id: "headline" }, "Show that your Lean 4 proof checks"),
        h("p", { class: "lede" }, "Share a receipt that anyone can verify, and keep the proof private."),
        h("div", { class: "actions" },
          h("a", { class: "primary", href: "#/examples" }, "Try an example receipt"),
          h("a", { href: "#/prove" }, "Create a receipt"),
          h("a", { href: "#/verify" }, "Verify a receipt"),
        ),
      ),
      h("aside", { class: "margin-note", "aria-label": "Project status" },
        h("strong", {}, "Research preview"),
        h("p", {}, "Not audited yet, and its formats will change."),
      ),
    ),

    h("section", { class: "lower", "aria-label": "About Margin" },
      h("div", { class: "workflow" },
        h("h2", {}, "How it works"),
        h("p", {}, "Margin runs a Lean kernel inside a zero-knowledge virtual machine. The kernel checks your proof there, and " +
          "the machine gives a receipt: one file that shows your theorem’s statement and hides its proof. Anyone can check it in " +
          "a second, in a browser."),
      ),
      h("div", { class: "workflow" },
        h("h2", {}, "Formally verified"),
        h("p", {}, "Margin’s guarantees are theorems, proved in Lean about ", link(`${repo}/blob/main/model/README.md`, "a model of the protocol"),
          " with an attacker in it:"),
        h("ul", {},
          item("Soundness", "a verifier accepts only statements that the kernels in the receipt checked."),
          item("Truth", "if one of these kernels is sound, and the library is true, so are the statements."),
          item("Approval", "the owner approved the receipt, and everyone whose work it uses is named."),
          item("Zero knowledge", "a receipt shows nothing of the proofs beyond what it lists."),
        ),
        h("p", {}, "The Rust code that decides what to accept is translated to Lean, and ",
          link(`${repo}/blob/main/core/README.md`, "proved to follow the model"), "."),
        h("p", {}, "The proof of Margin’s soundness has a receipt too: it is ", link("#/examples", "one of the examples"), "."),
      ),
      h("section", { class: "faq", id: "faq", "aria-labelledby": "faq-title" },
        h("h2", { id: "faq-title" }, "FAQ"),

        faq("What does an accepted receipt establish?",
          "That a Lean kernel accepted a proof of each statement shown, over the library shown, with no axioms but " +
          "`propext`, `Quot.sound` and `Classical.choice`. And that the holder of the owner’s key approved it: the key is a " +
          "pseudonym, unless they published it under their name."),
        faq("What is public, and what is hidden?",
          "Public: the statements, each definition of yours that they rest on, the axioms, the module’s name, your note and " +
          "your key’s hash.",
          "Hidden: the proofs, and the lemmas and definitions that only they use, with their names and their number."),
        faq("What is not verified?",
          h("p", {}, "The Lean kernel itself (nanoda), RISC Zero, the cryptography, and Margin’s thin layer between them, which is " +
            "tested. ", link("#/about", "The trust model"), " lists all of it, and says how to trust less.")),
        faq("Does the statement mean what its author says?",
          "Read it: that is why it is public, with the definitions that it rests on. Names marked † are the owner’s, and a line below " +
          "each statement says what its symbols stand for. `margin show` has your own Lean write it."),
        faq("Which projects can I use it on?",
          "Lake projects on Lean 4.35.0, Lean 4.36.0, Lean 4.37.0 or Lean 4.37.1, with or without Mathlib of the same version. " +
          "In a minute or two, a check tells you whether your theorem passes and what a reader would see.",
          "With another version of Mathlib it works too, but Mathlib’s definitions are then shown as if they were yours."),
        faq("How long does it take?",
          "On an NVIDIA RTX 4090: half a minute for a very small theorem, 21 minutes for one about real numbers, and 51 minutes for " +
          "Margin’s own soundness. Without such a GPU, it takes hours or days. Checking a receipt takes about a second."),
        faq("Does my proof leave my computer?",
          "No, if you make the receipt there. A machine that you rent for it sees the proof. Checking a receipt uploads nothing."),
        faq("Can a coding agent do it for me?",
          h("p", {}, "Yes. Give it the line on ", link("#/prove", "Create a receipt"), ". It points to ",
            link("agent.md", "instructions"), " that make it ask you before it proves or publishes anything.")),
        faq("Will my receipt stay valid?",
          "Not yet: the formats will change before the first stable release. Keep your sources and your key."),
        faq("Who makes Margin?",
          h("p", {}, "Matteo Busi, at Università Ca’ Foscari Venezia. It is free, and ", link(repo, "open source"), " (MIT).")),
      ),
    ),
  );
}
