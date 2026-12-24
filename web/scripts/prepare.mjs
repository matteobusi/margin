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
// Versions whose environment is, byte for byte, that of the entry of another one.
const same = { "4.37.1": ["4.37.0"] };
const versions = pinned.envs.filter((e) => !e.packages.length).flatMap((e) => [...(same[e.lean.version] ?? []), e.lean.version]);
const wants = versions.map((v) => `leanprover/lean4:v${v}`).join(" ");
if (sh.match(/^TOOLCHAINS="(.*)"$/m)?.[1] !== wants) fail(`prove.sh must accept exactly: ${wants}`);
for (const e of packages) {
  const line = `${e.packages[0].rev} leanprover/lean4:v${e.lean.version} v${e.lean.version} `;
  if (e.packages[0].name !== "mathlib" || !sh.includes(line)) fail(`prove.sh does not have: ${line}`);
}
for (const l of sh.match(/^MATHLIB="([^"]*)"$/m)[1].split("\n")) {
  if (!/^[0-9a-f]{40} leanprover\/lean4:v\S+ v\S+ [0-9a-f]{64}$/.test(l)) fail(`prove.sh: not a line of MATHLIB: ${l}`);
  if (!packages.some((e) => `v${e.lean.version}` === l.split(" ")[2])) fail(`no entry for: ${l}`);
}
const tag = sh.match(/^TAG="(.*)"$/m)?.[1];
if (!text("../public/agent.md").includes(`/${tag}/margin verify`)) fail(`agent.md does not name ${tag}`);
for (const v of versions) {
  for (const p of ["home", "prove"]) {
    if (!text(`../src/pages/${p}.ts`).includes(`Lean ${v}`)) fail(`${p}.ts does not name Lean ${v}`);
  }
}
const open = [...sh.matchAll(/^(SHA_\w+)="(.*)"$/gm)].filter((m) => !/^[0-9a-f]{64}$/.test(m[2])).map((m) => m[1]);
if (open.length && process.env.MARGIN_DRAFT !== "1") fail(`prove.sh has no hash yet for ${open.join(", ")} (MARGIN_DRAFT=1 to build anyway)`);
console.log("prepare: the site agrees with the release");
