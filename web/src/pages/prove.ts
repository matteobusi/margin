import { docPage, h } from "../dom";
import { commandBlock, setCommand } from "../result";

interface Env {
  name: string;
  lean?: string;
  mathlib?: string;
  legacy?: boolean;
}

export function renderProve(root: HTMLElement) {
  // Command builder.
  const module = input("module", "MyProject.Basic");
  const theorems = input("theorems", "my_theorem");
  const anonymous = h("input", { type: "checkbox", id: "anon" });
  const checkOnly = h("input", { type: "checkbox", id: "checkonly" });
  const download = commandBlock("");
  const run = commandBlock("");
  const claim = commandBlock("");
  const update = () => {
    const mod = module.value.trim() || "MyProject.Basic";
    const thms = theorems.value.trim().split(/[\s,]+/).filter(Boolean);
    const flags = [checkOnly.checked ? "--check-only" : "", anonymous.checked ? "--anonymous" : ""].filter(Boolean);
    setCommand(download, `curl -fsSLO ${new URL("prove.sh", document.baseURI).href}`);
    setCommand(run, ["bash prove.sh", ...flags, mod, ...(thms.length ? thms : ["my_theorem"])].join(" "));
    setCommand(claim, `~/.margin/bin/margin claim --note "Your Name" \\\n  margin-out/${thms[0] ?? "my_theorem"}.receipt ~/.margin/owner.key > claim.json`);
  };
  for (const el of [module, theorems, anonymous, checkOnly]) el.addEventListener("input", update);
  update();

  // Supported versions, from envs.json.
  const versions = h("tbody", {}, h("tr", {}, h("td", { colspan: "2", class: "note" }, "Loading…")));
  fetch("envs.json", { cache: "no-store" })
    .then((r) => r.json())
    .then((envs: Env[]) => {
      versions.replaceChildren(...envs.filter((e) => !e.legacy).map((e) => h("tr", {},
        h("td", {}, h("code", { title: e.lean ?? "" }, (e.lean ?? "?").replace(/^leanprover\/lean4:/, ""))),
        h("td", {}, e.mathlib ? h("span", {}, "Mathlib ", h("code", {}, e.mathlib.slice(0, 7))) : "core Lean only"),
      )));
    })
    .catch(() => versions.replaceChildren(h("tr", {}, h("td", { colspan: "2" }, "Could not load envs.json."))));

  const c = (s: string) => h("code", {}, s);
  docPage(root, {
    title: "Create a receipt",
    lede: "Run one script in your Lean project. It proves on your own computer; nothing about your project leaves it.",
    note: { label: "Pre-alpha", body: ["Do not rely on Margin for critical work yet."] },
  }).append(
    h("h2", {}, "Before you start"),
    h("p", {},
      "You need Linux (x86-64) or a Mac with Apple silicon, about 12 GB of memory, and a Lean 4 project built " +
      "with Lake. Your theorems must compile without ", c("sorry"), "."),
    h("p", {},
      "The project must use one of the versions below. If yours is missing, ",
      h("a", { href: "https://github.com/matteobusi/margin/issues" }, "open an issue"), "."),
    h("table", {},
      h("thead", {}, h("tr", {}, h("th", {}, "Lean version"), h("th", {}, "Library"))),
      versions),

    h("h2", {}, "Run the script"),
    h("p", {}, "Enter your module and theorems to fill in the commands."),
    h("div", { class: "builder" },
      h("label", { for: "module" }, "Module"), module,
      h("label", { for: "theorems" }, "Theorems"), theorems,
      h("label", { class: "check" }, checkOnly, "Only pre-check: a couple of minutes, no receipt"),
      h("label", { class: "check" }, anonymous, "Anonymous: no owner key, so nobody can ever claim authorship"),
    ),
    h("p", {}, "Download the script, then run it in the folder that contains your lakefile."),
    download,
    run,
    h("p", {},
      "The script is plain bash, and it only downloads. ", h("a", { href: "prove.sh", target: "_blank" }, "Read it"),
      " before you run it."),

    h("h2", {}, "What the script does"),
    h("ol", {},
      h("li", {}, "Reads ", c("lean-toolchain"), " and ", c("lake-manifest.json"),
        " to find your Lean and Mathlib versions."),
      h("li", {}, "On first use, downloads the margin tool and checks its SHA-256, downloads the library data for " +
        "your Mathlib version (1.8 GB) and creates an owner key in ", c("~/.margin"), ". Toolchains before " +
        "v4.35.0 ship no ", c("leanexport"), ", so it also builds ", c("lean4export"), " once."),
      h("li", {}, "Builds your project, exports the theorems and runs the same checker natively. This step rejects ",
        c("sorry"), ", ", c("native_decide"), " and new axioms, and estimates the proving time."),
      h("li", {}, "Asks before proving, then proves. Small theorems take minutes; a typical Mathlib result takes " +
        "about an hour on a 16-core machine. The receipt goes to ", c("margin-out/"), "."),
    ),

    h("h2", {}, "Share the receipt"),
    h("p", {},
      "Put the receipt next to a paper, on your web page or in a repository. Readers see the statements, not the proofs."),
    h("p", {},
      "Add a statement file too: your theorems with ", c(":= by sorry"), ". Reviewers can then run ",
      c("margin match"), " to confirm that the receipt proves exactly what you claim."),

    h("h2", {}, "Claim authorship"),
    h("p", {}, "To show that you wrote the proof, now or years later, sign the receipt with your owner key and publish the result."),
    claim,
    h("p", {},
      "Keep ", c("~/.margin/owner.key"), " secret and backed up. Without it, nobody can claim the receipt, including you."),

    h("details", {},
      h("summary", {}, "Use the margin tool directly"),
      h("p", {}, "The script wraps a few commands:"),
      h("pre", {},
        "margin keygen  owner.key\n" +
        "margin run     --key owner.key <env.cache> <Module> <out.receipt> <theorem>...\n" +
        "margin verify  [--claim claim.json] <receipt>\n" +
        "margin match   <receipt> <env.cache> <statement.ndjson> <theorem>...\n" +
        "margin claim   --note TEXT <receipt> owner.key"),
      h("p", {}, "Binaries are on the ", h("a", { href: "https://github.com/matteobusi/margin/releases" }, "releases page"), "."),
    ),
  );
}

function input(id: string, placeholder: string) {
  return h("input", { id, type: "text", placeholder, spellcheck: "false", autocomplete: "off" });
}
