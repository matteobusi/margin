// Before a build: copy the receipts of the examples, and check that the pages, `prove.sh` and `agent.md` say
// what the release says.
import fs from "node:fs";
const at = (p) => new URL(p, import.meta.url);
const text = (p) => fs.readFileSync(at(p), "utf8");
const fail = (m) => { console.error(`prepare: ${m}`); process.exit(1); };

for (const { dir, from } of JSON.parse(text("../public/examples/index.json"))) {
  fs.mkdirSync(at(`../public/examples/${dir}`), { recursive: true });
  for (const f of ["receipt.bin", "published.bin"]) {
    fs.copyFileSync(at(`../../shell/${from}/${f}`), at(`../public/examples/${dir}/${f}`));
  }
}

const sh = text("../public/prove.sh");
const pinned = JSON.parse(text("../../shell/verifier/release/pinned.json"));
const packages = pinned.envs.filter((e) => e.packages.length);
const wants = pinned.envs.filter((e) => !e.packages.length).map((e) => `leanprover/lean4:v${e.lean.version}`).join(" ");
if (sh.match(/^TOOLCHAINS="(.*)"$/m)?.[1] !== wants) fail(`prove.sh must accept exactly: ${wants}`);
for (const e of packages) {
  const line = `${e.packages[0].rev} leanprover/lean4:v${e.lean.version} v${e.lean.version} `;
  if (e.packages[0].name !== "mathlib" || !sh.includes(line)) fail(`prove.sh does not have: ${line}`);
}
const tag = sh.match(/^TAG="(.*)"$/m)?.[1];
if (!text("../public/agent.md").includes(`/${tag}/margin verify`)) fail(`agent.md does not name ${tag}`);
for (const e of pinned.envs) {
  for (const p of ["home", "prove"]) {
    if (!text(`../src/pages/${p}.ts`).includes(`Lean ${e.lean.version}`)) fail(`${p}.ts does not name Lean ${e.lean.version}`);
  }
}
const open = [...sh.matchAll(/^(SHA_\w+)="(.*)"$/gm)].filter((m) => !/^[0-9a-f]{64}$/.test(m[2])).map((m) => m[1]);
if (open.length && process.env.MARGIN_DRAFT !== "1") fail(`prove.sh has no hash yet for ${open.join(", ")} (MARGIN_DRAFT=1 to build anyway)`);
console.log("prepare: the site agrees with the release");
