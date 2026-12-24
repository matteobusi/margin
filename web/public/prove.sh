#!/usr/bin/env bash
# Margin: show that Lean's kernel rules accept your theorem, without showing the proof.
#
# In the directory of your Lake project:
#
#   curl -fsSL https://lean-margin.dev/prove.sh | bash -s -- MyProject.Basic my_theorem
#
# (or: MODULE,MODULE --all, for all theorems of these modules in one receipt)
#
# It builds your module, shows what a reader of the receipt will see, and tries the check without a
# proof (a minute or two). Then, on a machine with an NVIDIA GPU, it asks, and makes the receipt.
# Nothing about your project leaves this computer. Downloads go to ~/.margin; each is checked
# against a SHA-256 in this script.
#
# Options, before the module:
#   --check       stop before the proof
#   --yes         do not ask before the proof
#   --cpu         make the proof without a GPU: very slow (hours for the smallest theorem)
#   --note TEXT   a public note in the receipt
#   --key FILE    your owner's key (default ~/.margin/owner.key, made the first time)
#   --out DIR     a new directory for the results (default margin-out/THEOREM; with --all, margin-out/MODULE)
set -euo pipefail

main() {
TAG="v0.1.0-preview.3"
BASE="${MARGIN_BASE:-https://github.com/matteobusi/margin/releases/download/$TAG}"
R0VM_URL="https://github.com/risc0/risc0/releases/download/v3.1.0/cargo-risczero-x86_64-unknown-linux-gnu.tgz"
SHA_MARGIN="03ba102098b09a2a356af376b1aa24f0a97f0645ce5999304c012f178ca93a33"
SHA_PROVER="6c8d9eabda384add44b1495841899e6774f60cd75fa1b2e687f2271e09099a42"
SHA_GUEST="19b1deaf17d4d2ed0544fdf87ac98a25246f42dd04e1df9ea89b4817a077e885"
SHA_R0VM_TGZ="415ca205d4408f5d768b9e4d623f2aac6b869329a6cf965f0c57a88a6dbb5871"
# Lean versions whose `Init` this release accepts (shell/verifier/release/pinned.json).
# (`Init` is the same in 4.37.0 and 4.37.1.)
TOOLCHAINS="leanprover/lean4:v4.35.0 leanprover/lean4:v4.36.0 leanprover/lean4:v4.37.0 leanprover/lean4:v4.37.1"

# Mathlib releases that this release accepts: commit, toolchain, name of the environment, SHA-256 of its file of
# hashes. (v4.37.0 and v4.37.1 differ only in the file that names Lean's version: they are one environment.)
MATHLIB="56a005855ea17e0b0958f73ec801ae140b0a1679 leanprover/lean4:v4.35.0 v4.35.0 33317c19d02aabb895da99f49a8ced24bba1c45666c1693b46fbc82a185d1c3b
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 leanprover/lean4:v4.36.0 v4.36.0 53b5a9bfb427dca11cd7edf4acbbd3e6ef41bf5a0e1219dd882c0f5487635bae
b19a33db3379b26e9dd8e640ee93c4f0548fca0a leanprover/lean4:v4.37.0 v4.37.1 ddc3acaabdc6f5458648471074dfa3c00a031932ef25296b729d616060f98b8f
58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf leanprover/lean4:v4.37.1 v4.37.1 ddc3acaabdc6f5458648471074dfa3c00a031932ef25296b729d616060f98b8f"

say() { printf '\n==> %s\n' "$*" >&2; }
die() { printf 'error: %s\n' "$*" >&2; exit 1; }
usage() {
  echo "usage: prove.sh [--check] [--yes] [--cpu] [--note TEXT] [--key FILE] [--out DIR] MODULE THEOREM..." >&2
  echo "       prove.sh [options] MODULE[,MODULE...] --all" >&2
  exit 2
}

local home="${MARGIN_HOME:-$HOME/.margin}" check=0 yes=0 cpu=0 note="" key="" out=""
while [ $# -gt 0 ]; do
  case "$1" in
    --check) check=1 ;;
    --yes) yes=1 ;;
    --cpu) cpu=1 ;;
    --note | --key | --out)
      [ $# -ge 2 ] || usage
      case "$1" in --note) note="$2" ;; --key) key="$2" ;; --out) out="$2" ;; esac
      shift ;;
    -*) usage ;;
    *) break ;;
  esac
  shift
done
[ $# -ge 2 ] || usage
key="${key:-$home/owner.key}"
case " $* " in *" --all "*) out="${out:-margin-out/$1}" ;; *) out="${out:-margin-out/$2}" ;; esac

# ---- the computer and the project ----
[ "$(uname -s)-$(uname -m)" = Linux-x86_64 ] || die "this preview runs only on Linux, x86-64"
command -v lake >/dev/null || die "no \`lake\`: install Lean first (https://lean-lang.org/install/)"
[ -f lakefile.toml ] || [ -f lakefile.lean ] || die "no lakefile here: go to the top directory of your project"
[ -f lean-toolchain ] || die "no lean-toolchain here: go to the top directory of your project"
local lean; lean="$(tr -d '[:space:]' < lean-toolchain)"
case " $TOOLCHAINS " in
  *" $lean "*) ;;
  *) die "this project uses $lean. This preview accepts only: $TOOLCHAINS" ;;
esac
[ ! -e "$out" ] || die "$out exists already: remove it, or choose another with --out"

# ---- the environment: Lean's Init, or a Mathlib that this release knows ----
local rev tool name hash env_name="" env_hash=""
if [ -f lake-manifest.json ]; then
  while read -r rev tool name hash; do
    if [ "$tool" = "$lean" ] && grep -q "\"$rev\"" lake-manifest.json; then env_name="$name" env_hash="$hash"; fi
  done <<< "$MATHLIB"
  if [ -z "$env_name" ] && grep -q '"mathlib"' lake-manifest.json; then
    say "Note: this project does not use a Mathlib that this preview knows ($(cut -d: -f2 <<< "$MATHLIB" | cut -d' ' -f1 | paste -sd' '))."
    echo "What the theorem uses from Mathlib is proved again, and shown as if it were yours." >&2
  fi
fi

# ---- the tools ----
sha() { sha256sum "$1" | cut -d' ' -f1; }
fetch() { # URL SHA-256 FILE
  if [ -f "$3" ] && [ "$(sha "$3")" = "$2" ]; then return; fi
  echo "    downloading ${1##*/}" >&2
  curl -fL --progress-bar -o "$3.part" "$1" || die "cannot download $1"
  [ "$(sha "$3.part")" = "$2" ] || { rm -f "$3.part"; die "$1 is not the file that this script names"; }
  mv "$3.part" "$3"
}
say "Margin $TAG, in $home"
local dir="$home/$TAG"
mkdir -p "$dir"
fetch "$BASE/margin-linux-x86_64" "$SHA_MARGIN" "$dir/margin"
fetch "$BASE/margin-guest.bin" "$SHA_GUEST" "$dir/margin-guest.bin"
fetch "$R0VM_URL" "$SHA_R0VM_TGZ" "$dir/risczero.tgz"
local env=()
if [ -n "$env_name" ]; then
  fetch "$BASE/mathlib-$env_name.index" "$env_hash" "$dir/mathlib-$env_name.index"
  env=(--env "$dir/mathlib-$env_name.index")
fi
[ -x "$dir/r0vm" ] || tar -xzf "$dir/risczero.tgz" -C "$dir" r0vm
chmod +x "$dir/margin"
export RISC0_SERVER_PATH="$dir/r0vm"
if [ ! -f "$key" ]; then
  mkdir -p "$(dirname "$key")"
  "$dir/margin" key "$key" >&2
fi

# ---- try the check, without a proof ----
say "Checking $* over ${env_name:+Mathlib $env_name and }Lean's Init (no proof yet)"
mkdir -p "$(dirname "$out")"
"$dir/margin" prove "$@" --guest "$dir/margin-guest.bin" --key "$key" "${env[@]}" --note "$note" --out "$out" --prepare \
  < /dev/null | sed '/^Now, on a machine/,$d' | tee "$out.txt" \
  || { rm -rf "$out" "$out.txt"; die "not checked: see the message above"; }
mv "$out.txt" "$out/shown.txt"
local cycles; cycles="$(sed -n 's/^The guest accepts: \([0-9]*\) million cycles$/\1/p' "$out/shown.txt")"
[ -n "$cycles" ] || die "no cycle count: please report this"
echo "On an RTX 4090 the proof takes about $((cycles * 2 / 60 + 1)) minutes." >&2
[ "$check" = 0 ] || { say "Checked. No receipt was made. What a reader would see: $out/shown.txt"; return; }

# ---- prove ----
local gpu=0
if command -v nvidia-smi >/dev/null && nvidia-smi >/dev/null 2>&1; then gpu=1; fi
if [ "$gpu$cpu" = 00 ]; then
  say "Checked, but there is no NVIDIA GPU here, so no receipt was made."
  cat >&2 <<EOF
To make it on another Linux machine with an NVIDIA GPU (24 GB; Ubuntu 22.04 or later), run this
script there; or see "On another machine" at https://lean-margin.dev/#/prove
That machine will see your proof. $out/private holds it: do not publish that directory.
--cpu makes the proof here, but it takes hours or days.
EOF
  return
fi
if [ "$yes" = 0 ]; then
  local answer=""
  printf '\nMake the receipt now? [y/N] ' >&2
  { read -r answer < /dev/tty; } 2>/dev/null || die "nobody to ask: add --yes"
  case "$answer" in y | Y | yes) ;; *) say "Stopped. Nothing was proved."; return ;; esac
fi
say "Proving: keep this running"
if [ "$gpu" = 1 ] && [ "$cpu" = 0 ]; then
  fetch "$BASE/margin-prove-cuda-linux-x86_64" "$SHA_PROVER" "$dir/margin-prove"
  chmod +x "$dir/margin-prove"
  MARGIN_SEGMENT_PO2="${MARGIN_SEGMENT_PO2:-21}" \
    "$dir/margin-prove" "$dir/margin-guest.bin" "$out/private/input.bin" "$out/private/proof.bin" >&2
else
  "$dir/margin" prove-input "$dir/margin-guest.bin" "$out/private/input.bin" "$out/private/proof.bin" >&2
fi
"$dir/margin" pack "$out/private/proof.bin" "$out/private/published.bin" "$out/receipt.margin"
"$dir/margin" verify "$out/receipt.margin" > /dev/null
rm -r "$out/private"
say "Done. Publish this file: $out/receipt.margin"
echo "To read it as usual in Lean: $dir/margin show${env_name:+ --project .} $out/receipt.margin" >&2
echo "Anyone can check it at https://lean-margin.dev/#/verify or with \`margin verify\`." >&2
echo "Keep $key secret, and make a copy: it is what shows that the receipt is yours." >&2
}

main "$@"
