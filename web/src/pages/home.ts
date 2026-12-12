import { h } from "../dom";

function faq(question: string, ...answer: HTMLElement[]) {
  return h("details", {}, h("summary", {}, question), ...answer);
}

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
        h("strong", {}, "Pre-alpha"),
        h("p", {}, "Do not rely on Margin for critical work yet."),
      ),
    ),

    h("section", { class: "lower", "aria-labelledby": "workflow-title" },
      h("div", { class: "workflow" },
        h("h2", { id: "workflow-title" }, "How it works"),
        h("p", {}, "Create a receipt in your Lean project and share it with a reviewer. " +
          "They can verify it in their browser without seeing your proof."),
      ),
      h("section", { class: "faq", id: "faq", "aria-labelledby": "faq-title" },
        h("h2", { id: "faq-title" }, "FAQ"),
        faq("What does a valid receipt establish?",
          h("p", {}, "It certifies that Margin’s checker accepted the declarations under its axiom policy.")),
        faq("What does the verifier need to trust?",
          h("p", {}, "Verification relies on the Lean checker identified by the receipt, the Lean environment it used, " +
            "and the soundness of RISC Zero’s proof system."),
          h("p", {}, "Use checker IDs and environment roots from a source you trust. Check that the public theorem " +
            "statement and its definitions match what you intend to verify. ",
            h("a", { href: "#/about" }, "Read the trust model"), ".")),
        faq("What can someone see in the receipt?",
          h("p", {}, "The receipt includes the theorem statements and information about the definitions they use. " +
            "It omits the proof terms.")),
        faq("Does anything get uploaded during verification?",
          h("p", {}, "The browser checks the receipt locally, without a Lean installation.")),
        faq("Can I rely on Margin for critical work?",
          h("p", {}, "Margin is pre-alpha. Use it for experiments and evaluation.")),
      ),
    ),
  );
}
