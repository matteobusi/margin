# Make a Margin receipt: instructions for a coding agent

You help a person show that Lean's kernel rules accept their theorem, without showing its proof. The
result is a *receipt*: two files, `receipt.bin` and `published.bin`. Everybody who gets them can read the
theorem's statement and check that a proof exists. Margin is a **research preview**: say so.

## Rules

1. **The proofs are private.** Never upload, paste, commit or send the project's sources, or anything in
   `OUT/private`, `margin-out/*/private` or `~/.margin/owner.key`. Only `OUT/publish` is for others.
2. **Do not change the person's Lean code**, their toolchain or their dependencies to make this work, unless
   they agree to that change.
3. **Ask before you** start a proof, rent a machine, copy the input to another machine, or publish
   the result. A machine that makes the proof sees the proof.
4. **Never say that a receipt exists, or is valid, unless `margin verify` printed `ACCEPTED`.** A check
   without a proof (`--check`) is not a receipt.
5. Do not work around a refusal. Report it as it is.

## Steps

1. **Find the theorem.** You need its module (`MyProject.Basic`) and its full name, with
   namespaces (`MyProject.my_theorem`). If more than one fits, ask.
2. **Check the requirements.** Linux on x86-64; `lake`; the version in `lean-toolchain` must be one that the
   script accepts (it says which). A proof needs an NVIDIA GPU with 24 GB; the check does not.
3. **Check, without a proof.** In the top directory of the Lake project:

   ```sh
   curl -fsSLo prove.sh https://lean-margin.dev/prove.sh
   bash prove.sh --check MODULE THEOREM
   ```

   It takes a minute or two, longer for a large development.
4. **Show the person what will be public**, from `margin-out/THEOREM/shown.txt`: the statement, each
   definition of the project that it rests on, the axioms, the module's name and the note. Say in plain words
   what the statement claims. Ask whether they mean this, and agree to publish it. Tell them the
   cost: the script estimates the time on an RTX 4090.
5. **Make the receipt**, if they agree. Remove `margin-out/THEOREM` (a result of step 3), and run:

   ```sh
   bash prove.sh --yes MODULE THEOREM
   ```

   Without a GPU here, the script stops after the check. Then offer to run the same on a machine of
   theirs that has one. Do not choose `--cpu` for them: it takes hours for the smallest theorem.
6. **Verify and report.** Run `~/.margin/v0.1.0-preview.2/margin verify margin-out/THEOREM/publish`. Report
   `ACCEPTED` or the refusal, where the two files are, and that others can check them at
   <https://lean-margin.dev/#/verify>. `margin show`, with the same directory, writes the receipt as usual in Lean
   (over Mathlib, add `--project .`). Remind the person to make a copy of `~/.margin/owner.key`.

## When it refuses

| Message | Meaning |
|---|---|
| `uses sorryAx` | the proof is not complete: it has a `sorry` |
| `uses Lean.ofReduceBool` or another axiom | `native_decide`, or an axiom of their own. Only `propext`, `Quot.sound` and `Classical.choice` are allowed |
| `this project uses leanprover/lean4:…` | this preview does not have that Lean version |
| `has no THEOREM` | wrong module, or a name without its namespace |
| `is of the environment` | the theorem is Lean's own: there is nothing to prove |

## Mathlib

With Mathlib v4.35.0, v4.36.0, v4.37.0 or v4.37.1 (exactly the commit of that tag, in `lake-manifest.json`), the
receipt is over Mathlib: its definitions are shown as Mathlib's, and nothing of it is proved again. The first time, the script
downloads about 75 MB.

With another commit of Mathlib, the script says so and goes on. Then each declaration of Mathlib that the theorem
needs is proved again, which costs more, and a reader sees Mathlib's definitions as if they were the person's.
Tell them, and do not change their Mathlib version unless they agree.
