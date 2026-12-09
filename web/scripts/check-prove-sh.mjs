// Checks that the environment table in public/prove.sh agrees with public/envs.json.
import fs from "node:fs";
const sh = fs.readFileSync(new URL("../public/prove.sh", import.meta.url), "utf8");
// Legacy entries (older root formats) stay accepted for old receipts but are not offered.
const envs = JSON.parse(fs.readFileSync(new URL("../public/envs.json", import.meta.url), "utf8")).filter((e) => !e.legacy);
const table = sh.match(/^ENVS="\n([\s\S]*?)^"/m)?.[1];
if (!table) throw new Error("prove.sh: ENVS table not found");
const rows = table.trim().split("\n").map((l) => l.split("|"));
const fail = (m) => { console.error("check-prove-sh: " + m); process.exit(1); };
if (rows.length !== envs.length) fail(`prove.sh lists ${rows.length} environments, envs.json ${envs.length}`);
for (const [id, lean, mathlib, root] of rows) {
  const e = envs.find((x) => x.env_root === root);
  if (!e) fail(`${id}: root ${root} not in envs.json`);
  if (e.lean !== lean) fail(`${id}: toolchain ${lean} vs envs.json ${e.lean}`);
  if ((e.mathlib ?? "-") !== mathlib) fail(`${id}: Mathlib ${mathlib} vs envs.json ${e.mathlib ?? "-"}`);
}
console.log(`check-prove-sh: ${rows.length} environments agree`);

// The release signing key embedded in prove.sh must be the published one.
const pem = fs.readFileSync(new URL("../public/release-signing.pem", import.meta.url), "utf8").trim();
const embedded = sh.match(/^RELEASE_PEM="\n([\s\S]*?)\n"/m)?.[1]?.trim();
if (embedded !== pem) throw new Error("prove.sh: RELEASE_PEM differs from public/release-signing.pem");
console.log("check-prove-sh: release key agrees");
