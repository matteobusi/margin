import { h, withCode } from "../dom";

/** Paragraphs with `code`; an element is taken as it is. */
function faq(question: string, ...answer: (string | HTMLElement)[]) {
  return h("details", {}, h("summary", {}, question),
    ...answer.map((a) => (typeof a === "string" ? h("p", {}, ...withCode(a)) : a)));
}

const link = (href: string, text: string) => h("a", { href }, text);
const repo = "https://github.com/matteobusi/margin";

export function renderHome(root: HTMLElement) {
  root.append(
    h("section", { class: "intro", "aria-labelledby": "headline" },
      h("div", {},
        h("h1", { id: "headline" }, "Show that your Lean 4 proof checks"),
        h("p", { class: "lede" }, "Share a receipt that anyone can verify while keeping the proof private."),
        h("div", { class: "actions" },
          h("a", { class: "primary", href: "#/examples" }, "Try an example receipt"),
          h("a", { href: "#/prove" }, "Create a receipt"),
          h("a", { href: "#/verify" }, "Verify a receipt"),
        ),
      ),
      h("aside", { class: "margin-note", "aria-label": "Project status" },
        h("strong", {}, "Research preview"),
        h("p", {}, "Do not rely on Margin for claims that matter yet."),
      ),
    ),

    h("section", { class: "lower", "aria-labelledby": "workflow-title" },
      h("div", { class: "workflow" },
        h("h2", { id: "workflow-title" }, "How it works"),
        h("p", {}, "Margin runs a Lean kernel inside a zero-knowledge virtual machine. The kernel checks your " +
          "proof there, and the machine gives a receipt: it shows your theorem’s statement and hides its proof. " +
          "A reader checks the receipt in a second, in a browser."),
      ),
      h("section", { class: "faq", id: "faq", "aria-labelledby": "faq-title" },
        h("h2", { id: "faq-title" }, "FAQ"),

        faq("What does an accepted receipt establish?",
          "That the kernel named in the receipt accepted a proof of each statement shown, over the Lean library " +
          "shown, with no axioms but `propext`, `Quot.sound` and `Classical.choice`. So if that kernel is sound and " +
          "the library is right, the statements are true.",
          "It also shows that the holder of the owner’s key approved it. The key is a pseudonym: it says who they " +
          "are only if they published it under their name."),
        faq("What stays hidden, and what does a reader see?",
          "A reader sees the statements, every definition that they rest on (in full, or the statement could mean " +
          "anything), the axioms, the module’s name, your note and your key’s hash.",
          "Proofs stay hidden, and so do the lemmas and definitions that only the proofs use: also their names and " +
          "their number. The receipt’s size does not tell how long the proof is."),
        faq("Does my proof leave my computer?",
          "No, if you make the receipt on your own machine. If you use another machine, that machine sees the proof: " +
          "the zero knowledge is towards readers, not towards the computer that does the work."),
        faq("What must I trust to believe a receipt?",
          "The proof system (RISC Zero), SHA-256 and ML-DSA; the Lean kernel in the receipt (nanoda) and the small " +
          "adapter around it, which are tested but not proved; the list of good programs and environments in the " +
          "verifier; and, on this page, this website.",
          "The part that decides what to accept is proved, in Lean, to follow a model with an attacker in it.",
          h("p", {}, link("#/about", "The trust model"), " has the details, and how to remove this website and " +
            "Margin’s lists from what you trust.")),
        faq("Can a false statement get a receipt?",
          "Only through a flaw in something on that list. That has happened: the first versions (0.0.1 to 0.0.9) " +
          "had flaws, and their receipts must not be used. This version was redesigned from a machine-checked model, " +
          "which excludes the last of those flaws. No external expert has audited it yet."),
        faq("How do I know that the statement means what its author says?",
          "Read it: that is why it is public. It is shown as the kernel sees it, without notation, and with the " +
          "definitions it rests on. The command `margin show` has your own Lean write it with the usual notation. The owner’s names are marked with †, and numbered, because two names can look alike. " +
          "Margin proves the formal statement, not its reading in words."),
        faq("Which projects can I use it on?",
          "Lake projects on Lean 4.35.0, Lean 4.36.0, Lean 4.37.0 or Lean 4.37.1, on Linux. The script tells you in a minute or two whether your theorem passes, and " +
          "what a reader would see, before any long computation.",
          "`sorry`, `native_decide` and axioms of your own are refused."),
        faq("Does it work with Mathlib?",
          "Yes. With Mathlib v4.35.0, v4.36.0, v4.37.0 or v4.37.1, a receipt is directly over Mathlib: readers see its definitions as Mathlib’s, and " +
          "nothing of it is proved again.",
          "With another version, what your theorem uses from Mathlib is proved again in the receipt, and Mathlib’s " +
          "definitions are shown as if they were yours. More versions are planned.",
          "We took Mathlib’s compiled files from its servers. Lean’s kernel checked all their proofs again, but we have not " +
          "yet built Mathlib from source to confirm its definitions."),
        faq("How long does it take?",
          "On an NVIDIA RTX 4090: about 33 seconds for a very small theorem, 15 minutes for the irrationality of √2, " +
          "and about 80 minutes for a real result on a security protocol. Without such a GPU, " +
          "the smallest theorem takes hours.",
          "Checking a receipt takes about a second."),
        faq("Can a coding agent do it for me?",
          h("p", {}, "Yes. Give it the line on ", link("#/prove", "Create a receipt"), ". It points to ",
            link("agent.md", "instructions"), " that make it ask you before it proves or publishes anything.")),
        faq("Does anything get uploaded when I verify?",
          "No. The browser checks the files itself, and you do not need Lean."),
        faq("Will my receipt stay valid?",
          "Not yet. The formats will change before the first stable release. Keep your sources and your key, and make " +
          "the receipt again then."),
        faq("Is it safe against quantum computers?",
          "Margin uses only hash-based proofs and ML-DSA signatures, which are believed to be. It uses no elliptic curves."),
        faq("Who makes Margin, and what does it cost?",
          h("p", {}, "Matteo Busi, at Università Ca’ Foscari Venezia. It is free, and ", link(repo, "open source"), " (MIT).")),
      ),
    ),
  );
}
