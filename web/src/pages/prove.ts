import { docPage, h } from "../dom";
import { commandBlock, setCommand } from "../result";

const site = "https://lean-margin.dev";

export function renderProve(root: HTMLElement) {
  const module = input("module", "MyProject.Basic");
  const theorem = input("theorem", "MyProject.my_theorem");
  const run = commandBlock("");
  const agent = commandBlock("");
  const update = () => {
    const mod = module.value.trim() || "MyProject.Basic";
    const names = theorem.value.trim().split(/[\s,]+/).filter(Boolean).join(" ") || "MyProject.my_theorem";
    setCommand(run, `curl -fsSL ${site}/prove.sh | bash -s -- ${mod} ${names}`);
    setCommand(agent, `Read ${site}/agent.md and follow it to make a Margin receipt for the theorem ${names} (module ${mod}) of this project.`);
  };
  for (const el of [module, theorem]) el.addEventListener("input", update);
  update();

  const c = (s: string) => h("code", {}, s);
  docPage(root, {
    title: "Create a receipt",
    lede: "One command, in the directory of your Lean project. It runs on your computer, and your project does not leave it.",
    note: { label: "Research preview", body: ["Do not rely on Margin for claims that matter yet."] },
  }).append(
    h("div", { class: "builder" },
      h("label", { for: "module" }, "Module"), module,
      h("label", { for: "theorem" }, "Theorem"), theorem,
    ),
    h("h2", {}, "Run it yourself"),
    run,
    h("p", {},
      "It builds the module, shows what a reader will see, and lets the kernel check the proof: a minute or two, " +
      "longer for a large development. Then it asks before it makes the receipt. ",
      h("a", { href: "prove.sh", target: "_blank" }, "Read the script"), " first if you like: it checks each file that it " +
      "downloads against a hash. Add ", c("--check"), " before the module to stop before the proof."),

    h("h2", {}, "Or ask your coding agent"),
    agent,
    h("p", {},
      "The ", h("a", { href: "agent.md", target: "_blank" }, "instructions"), " tell the agent to keep the proof private, " +
      "to show you what will be public, and to ask before it proves or publishes anything."),

    h("h2", {}, "What you need"),
    h("ul", {},
      h("li", {}, "Linux on x86-64, and a Lake project on Lean 4.35.0, Lean 4.36.0, Lean 4.37.0 or Lean 4.37.1."),
      h("li", {}, "For the receipt itself, an NVIDIA GPU with 24 GB, and Ubuntu 22.04 or a system as recent. An RTX 4090 " +
        "takes from half a minute to an hour and a half. The check before it needs no GPU."),
      h("li", {}, "A theorem without ", c("sorry"), ", ", c("native_decide"), " or axioms of your own."),
    ),
    h("p", {},
      "With Mathlib v4.35.0, v4.36.0, v4.37.0 or v4.37.1, the receipt is directly over Mathlib. With another version of Mathlib it works too, but what your " +
      "theorem uses from it is proved again, and its definitions are shown as if they were yours."),
    h("p", {},
      "For all theorems of a module in one receipt, write ", c("--all"), " in place of the theorem. Private ones stay hidden."),

    h("h2", {}, "Publish it"),
    h("p", {},
      "Publish the two files in ", c("margin-out/THEOREM/publish"), ". Never publish ", c("margin-out/THEOREM/private"),
      ": it can hold the proof."),
    h("p", {},
      "Keep ", c("~/.margin/owner.key"), " secret, and make a copy. The receipt shows the hash of its public key: the key is what ties " +
      "the receipt to you."),

    h("h2", {}, "On another machine"),
    h("p", {},
      "Without a GPU here, run the same command on a machine that has one. That machine sees your proof, so rent one only " +
      "if you accept that. The receipt then needs no trust in it: anyone who checks the receipt finds out if it is wrong."),
  );
}

function input(id: string, placeholder: string) {
  return h("input", { id, type: "text", placeholder, spellcheck: "false", autocomplete: "off" });
}
