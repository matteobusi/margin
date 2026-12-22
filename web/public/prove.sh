#!/usr/bin/env bash
# margin prove.sh: prove Lean 4 theorems in zero knowledge, on your own machine.
#
# Run it in the root of your Lake project:
#
#   bash prove.sh MyProject.Basic my_theorem [more_theorems...]
#
# What it does (nothing leaves your machine; downloads go to ~/.margin):
#   1. checks that your project uses a supported Lean / Mathlib version;
#   2. downloads the margin CLI for your platform and checks its SHA-256 (and, with
#      OpenSSL >= 3.5, the release's ML-DSA-87 signature);
#   3. finds the exporter: leanexport, shipped with Lean v4.35.0 and later (older
#      toolchains: builds the standalone lean4export once);
#   4. gets the environment cache for your Lean / Mathlib version (once);
#   5. builds your project, exports the theorems, pre-checks them natively and
#      estimates the proving time;
#   6. proves them in the zkVM and writes a receipt to ./margin-out/.
#
# Options:
#   --check-only     stop after the pre-check and the cycle estimate (no proof)
#   --anonymous      no owner key: the receipt is anonymous and nobody (not even
#                    you) can ever claim authorship
#   --key FILE       owner key (default ~/.margin/owner.key, created on first use)
#   --out DIR        output directory (default ./margin-out)
#   --open-theorems  open library theorems in full (only if the pre-check asks)
#   -y, --yes        do not ask before starting a long proof
#
# Environment overrides: MARGIN_HOME (default ~/.margin), MARGIN_BIN (use this margin binary),
# MARGIN_EXPORTER (use this exporter binary instead of leanexport / lean4export).
set -euo pipefail

# ---- pinned versions ---------------------------------------------------------------
MARGIN_VERSION="v0.0.9"
MARGIN_REPO="matteobusi/margin"
# SHA-256 of the release binaries. Filled in when a release is published; while empty,
# the script checks against the release's SHA256SUMS file instead (and says so).
SHA_LINUX_X86_64="87a2a37020e5f950c6c28f6e12ddba9bddd42f170bcf3eb10f77e6ce7d3550f6"
SHA_MACOS_ARM64="a1e221f5281fc50a77c8cba6e195609ff18f40abe2e470aab2f01c7faa33bc93"
# ML-DSA-87 release signing key (same as release-signing.pem on the website). Releases
# from v0.0.4 on sign their SHA256SUMS files with it; checked when OpenSSL >= 3.5 is found.
RELEASE_PEM="
-----BEGIN PUBLIC KEY-----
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
f/zKCIPtePkrgQGOoLBRRcAbkNuzdA==
-----END PUBLIC KEY-----
"
# Standalone exporter, only for toolchains before v4.35.0 (which ship no leanexport).
# Upstream deprecated it in favour of leanexport; both write identical exports.
LEAN4EXPORT_URL="https://github.com/leanprover/lean4export"
LEAN4EXPORT_REV="df81913eee5519d5a88ae5b0fd701b5298cc29ab"
# Supported environments, one per line:
#   id | Lean toolchain | Mathlib commit ("-" = core Lean only) | env_root | export root module
# Must agree with envs.json (checked by web/scripts/check-prove-sh.mjs at build time).
ENVS="
mathlib-5d3d31c|leanprover/lean4:v4.37.0-rc1|5d3d31c50c7b58ed18150f0b58034c12cf3c6afa|f75c9e41d45597b769eda65eb986fbc722f351cb3fb8791c08208d6fb9022b4d|Mathlib
mathlib-56a0058|leanprover/lean4:v4.35.0|56a005855ea17e0b0958f73ec801ae140b0a1679|62e6e627c80e313ecec26d22a1ee5ace849a10806d75914447b7698765063b4c|Mathlib
mathlib-8f9d9cf|leanprover/lean4:v4.28.0|8f9d9cff6bd728b17a24e163c9402775d9e6a365|bb878a116f7787b00ad3b56a9ef2b12062db6f155332454b0081829db34b1af0|Mathlib
lean-v4.36.0-init|leanprover/lean4:v4.36.0|-|4294b723dc351996b85c6ec00db86ddb2775cf42bee36122e62cfafd8aaa8d0e|Init
"
# Rough CPU proving speed, for the estimate only (cycles per second).
CYCLES_PER_SEC=8000

# ---- helpers -----------------------------------------------------------------------
if [ -t 2 ]; then B=$'\033[1m'; D=$'\033[2m'; R=$'\033[31m'; G=$'\033[32m'; Y=$'\033[33m'; N=$'\033[0m'
else B=""; D=""; R=""; G=""; Y=""; N=""; fi
step() { printf '\n%s==> %s%s\n' "$B" "$*" "$N" >&2; }
info() { printf '    %s\n' "$*" >&2; }
warn() { printf '%s    warning: %s%s\n' "$Y" "$*" "$N" >&2; }
die()  { printf '%serror: %s%s\n' "$R" "$*" "$N" >&2; exit 1; }
need() { command -v "$1" >/dev/null 2>&1 || die "$1 is required but not installed. $2"; }
sha256() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }
human_secs() { local s=$1; if [ "$s" -lt 120 ]; then echo "${s} s"; elif [ "$s" -lt 7200 ]; then echo "$((s / 60)) min"; else echo "$((s / 3600)) h $(((s % 3600) / 60)) min"; fi; }
usage() { sed -n '2,28p' "$0" | sed 's/^# \{0,1\}//'; exit "${1:-0}"; }

# ---- arguments ---------------------------------------------------------------------
MARGIN_HOME="${MARGIN_HOME:-$HOME/.margin}"
CHECK_ONLY=0; ANON=0; YES=0; OPEN=""; KEY="$MARGIN_HOME/owner.key"; OUT="margin-out"; POS=()
while [ $# -gt 0 ]; do
  case "$1" in
    --check-only) CHECK_ONLY=1 ;;
    --anonymous) ANON=1 ;;
    --open-theorems) OPEN="--open-theorems" ;;
    -y|--yes) YES=1 ;;
    --key) [ $# -ge 2 ] || die "--key needs a file"; KEY="$2"; shift ;;
    --out) [ $# -ge 2 ] || die "--out needs a directory"; OUT="$2"; shift ;;
    -h|--help) usage 0 ;;
    -*) die "unknown option $1 (see --help)" ;;
    *) POS+=("$1") ;;
  esac
  shift
done
[ ${#POS[@]} -ge 2 ] || { printf 'usage: bash prove.sh [options] <Module> <theorem>...\n\n' >&2; usage 2; }
MODULE="${POS[0]}"; THEOREMS=("${POS[@]:1}")

warn "known flaw in $MARGIN_VERSION and earlier: a dishonest prover can make a receipt show a false
    statement as proved. Do not rely on receipts. See https://github.com/matteobusi/margin#readme"

# ---- 1. project --------------------------------------------------------------------
step "Checking your project"
[ -f lean-toolchain ] || die "no lean-toolchain here. Run this script in the root of your Lake project."
[ -f lakefile.lean ] || [ -f lakefile.toml ] || die "no lakefile.lean or lakefile.toml here. Run this script in the root of your Lake project."
need git ""; need curl ""; need lake "Install Lean with elan: https://lean-lang.org/install/"
TOOLCHAIN="$(tr -d '[:space:]' < lean-toolchain)"
info "Lean toolchain: $TOOLCHAIN"

MATHLIB_REV="-"
if [ -f lake-manifest.json ]; then
  obj="$(awk 'p { obj = obj $0 "\n"; if ($0 ~ /\}/) { if (obj ~ /"name": *"mathlib"/) printf "%s", obj; obj = "" } } /"packages"/ { p = 1 }' lake-manifest.json)"
  if [ -n "$obj" ]; then
    rev="$(printf '%s' "$obj" | sed -n 's/.*"rev": *"\([0-9a-f]*\)".*/\1/p')"
    dir="$(printf '%s' "$obj" | sed -n 's/.*"dir": *"\([^"]*\)".*/\1/p')"
    if [ -n "$rev" ]; then MATHLIB_REV="$rev"
    elif [ -n "$dir" ]; then MATHLIB_REV="$(git -C "$dir" rev-parse HEAD 2>/dev/null)" || die "cannot read the Mathlib commit in $dir"
    else die "cannot find the Mathlib commit in lake-manifest.json"; fi
  fi
fi
[ "$MATHLIB_REV" = "-" ] && info "Mathlib: not used" || info "Mathlib: $MATHLIB_REV"

ENV_LINE=""
while IFS='|' read -r id tc ml root mod; do
  [ -n "$id" ] || continue
  if [ "$tc" = "$TOOLCHAIN" ] && [ "$ml" = "$MATHLIB_REV" ]; then ENV_LINE="$id|$root|$mod"; fi
done <<< "$ENVS"
if [ -z "$ENV_LINE" ]; then
  printf '%serror: this Lean / Mathlib version is not supported (yet).%s\n\nSupported versions:\n' "$R" "$N" >&2
  while IFS='|' read -r id tc ml root mod; do
    [ -n "$id" ] || continue
    if [ "$ml" = "-" ]; then printf '  %-28s core Lean only\n' "$tc" >&2
    else printf '  %-28s Mathlib %s\n' "$tc" "$ml" >&2; fi
  done <<< "$ENVS"
  printf '\nSet lean-toolchain (and the Mathlib rev in your lakefile) to one of these, then run\n`lake update` and try again.\n' >&2
  exit 1
fi
IFS='|' read -r ENV_ID ENV_ROOT ENV_MODULE <<< "$ENV_LINE"
info "environment: $ENV_ID (root ${ENV_ROOT:0:16}…)"
mkdir -p "$MARGIN_HOME/bin" "$MARGIN_HOME/envs"

# ---- 2. margin ------------------------------------------------------------------------
step "Getting margin $MARGIN_VERSION"
if [ -n "${MARGIN_BIN:-}" ]; then
  MARGIN="$MARGIN_BIN"; info "using MARGIN_BIN=$MARGIN"
else
  case "$(uname -s)-$(uname -m)" in
    Linux-x86_64) ASSET="margin-linux-x86_64"; SUMS="SHA256SUMS-linux"; PIN="$SHA_LINUX_X86_64" ;;
    Darwin-arm64) ASSET="margin-macos-arm64"; SUMS="SHA256SUMS-macos"; PIN="$SHA_MACOS_ARM64" ;;
    *) die "no prebuilt margin for $(uname -s) $(uname -m). Build it from source (see the README), then set MARGIN_BIN." ;;
  esac
  MARGIN="$MARGIN_HOME/bin/margin-$MARGIN_VERSION"
  if [ ! -x "$MARGIN" ]; then
    base="https://github.com/$MARGIN_REPO/releases/download/$MARGIN_VERSION"
    info "downloading $base/$ASSET"
    curl -fL --progress-bar -o "$MARGIN.part" "$base/$ASSET" || die "download failed"
    if command -v openssl >/dev/null 2>&1 && openssl list -signature-algorithms 2>/dev/null | grep -qi 'ml-dsa-87'; then
      # Post-quantum check of the release's own checksum file.
      sigdir="$(mktemp -d)"
      printf '%s\n' "$RELEASE_PEM" | sed '/^$/d' > "$sigdir/release.pem"
      curl -fsSL -o "$sigdir/$SUMS" "$base/$SUMS" || die "cannot download $SUMS"
      curl -fsSL -o "$sigdir/$SUMS.sig" "$base/$SUMS.ml-dsa-87.sig" || die "cannot download $SUMS.ml-dsa-87.sig"
      openssl pkeyutl -verify -pubin -inkey "$sigdir/release.pem" -rawin -in "$sigdir/$SUMS" -sigfile "$sigdir/$SUMS.sig" >/dev/null 2>&1 \
        || die "the ML-DSA-87 signature on $SUMS does not verify"
      signed="$(awk -v a="$ASSET" '$2 == a { print $1 }' "$sigdir/$SUMS")"
      rm -rf "$sigdir"
      [ -n "$signed" ] || die "$SUMS has no checksum for $ASSET"
      [ -z "$PIN" ] || [ "$PIN" = "$signed" ] || die "signed checksum differs from the one pinned in this script"
      PIN="$signed"; info "release signature (ML-DSA-87) OK"
    elif [ -z "$PIN" ]; then
      warn "no pinned checksum in this script and no OpenSSL >= 3.5 to check signatures; using the release's $SUMS"
      PIN="$(curl -fsSL "$base/$SUMS" | awk -v a="$ASSET" '$2 == a { print $1 }')"
      [ -n "$PIN" ] || die "cannot read the checksum of $ASSET from $SUMS"
    fi
    [ "$(sha256 "$MARGIN.part")" = "$PIN" ] || { rm -f "$MARGIN.part"; die "checksum mismatch for $ASSET"; }
    chmod +x "$MARGIN.part"; mv "$MARGIN.part" "$MARGIN"
  fi
  ln -sf "margin-$MARGIN_VERSION" "$MARGIN_HOME/bin/margin"
fi
info "checker image ID: $("$MARGIN" image-id)"

# ---- 3. exporter -------------------------------------------------------------------
step "Finding the exporter for $TOOLCHAIN"
[ -z "${MARGIN_EXPORTER:-}" ] && [ -n "${MARGIN_LEAN4EXPORT:-}" ] && MARGIN_EXPORTER="$MARGIN_LEAN4EXPORT"
if [ -n "${MARGIN_EXPORTER:-}" ]; then
  EXPORTER="$MARGIN_EXPORTER"; info "using MARGIN_EXPORTER=$EXPORTER"
elif lake env sh -c 'command -v leanexport' >/dev/null 2>&1; then
  EXPORTER="leanexport"; info "leanexport (shipped with $TOOLCHAIN)"
else
  L4E_DIR="$MARGIN_HOME/lean4export/$(printf '%s' "$TOOLCHAIN" | tr '/:' '__')"
  EXPORTER="$L4E_DIR/.lake/build/bin/lean4export"
  if [ ! -x "$EXPORTER" ]; then
    info "$TOOLCHAIN has no leanexport; building lean4export ${LEAN4EXPORT_REV:0:7} (a few minutes, once)"
    rm -rf "$L4E_DIR"
    git clone -q "$LEAN4EXPORT_URL" "$L4E_DIR"
    git -C "$L4E_DIR" -c advice.detachedHead=false checkout -q "$LEAN4EXPORT_REV"
    printf '%s\n' "$TOOLCHAIN" > "$L4E_DIR/lean-toolchain"
    (cd "$L4E_DIR" && lake build lean4export >&2) || die "building lean4export failed"
  fi
  info "$EXPORTER"
fi
export MARGIN_EXPORTER="$EXPORTER"

# ---- 4. environment cache ----------------------------------------------------------
step "Getting the environment cache ($ENV_ID)"
CACHE="$MARGIN_HOME/envs/$ENV_ID.cache"
env_root_of() { "$MARGIN" env root "$1" 2>/dev/null | awk '/env_root:/ { print $2 }'; }
if [ ! -f "$CACHE" ]; then
  url="https://github.com/$MARGIN_REPO/releases/download/$MARGIN_VERSION/$ENV_ID.cache"
  info "trying $url"
  if curl -fL --progress-bar -o "$CACHE.part" "$url"; then
    info "checking the downloaded cache against the published root (1-2 min)"
    got="$(env_root_of "$CACHE.part")"
    [ "$got" = "$ENV_ROOT" ] || { rm -f "$CACHE.part"; die "downloaded cache has root $got, expected $ENV_ROOT"; }
  else
    rm -f "$CACHE.part"
    info "not available for download; building it from your installed $ENV_MODULE (once)."
    [ "$ENV_MODULE" = "Mathlib" ] && info "Mathlib: about 30 min, 13 GB RAM and 8 GB of temporary disk space."
    [ "$ENV_MODULE" = "Mathlib" ] && { lake exe cache get >&2 || warn "lake exe cache get failed; lake build may take long"; }
    [ "$ENV_MODULE" = "Mathlib" ] && { lake build Mathlib >&2 || die "lake build Mathlib failed"; }
    tmp="$MARGIN_HOME/envs/$ENV_ID.ndjson.part"
    lake env "$EXPORTER" "$ENV_MODULE" > "$tmp" || { rm -f "$tmp"; die "exporting $ENV_MODULE failed"; }
    got="$("$MARGIN" env cache "$tmp" "$CACHE.part" | awk '/env_root:/ { print $2 }')"
    rm -f "$tmp"
    [ "$got" = "$ENV_ROOT" ] || { rm -f "$CACHE.part"; die "your $ENV_MODULE gives root $got, expected $ENV_ROOT. Is your checkout modified?"; }
  fi
  mv "$CACHE.part" "$CACHE"
fi
info "$CACHE"

# ---- 5. owner key ------------------------------------------------------------------
KEY_ARGS=()
if [ "$ANON" = 1 ]; then
  step "Owner key: none (anonymous receipt)"
else
  step "Owner key"
  if [ ! -f "$KEY" ]; then
    mkdir -p "$(dirname "$KEY")"
    "$MARGIN" keygen "$KEY" > "$KEY.pub.txt"
    info "created $KEY (keep it secret, back it up: it is how you claim authorship later)"
  fi
  # Keys from before v0.0.5 recorded their Ed25519 public key; the receipt shows the owner.
  [ -f "$KEY.pub.txt" ] && grep -q 'ML-DSA' "$KEY.pub.txt" && info "$(grep 'receipt owner' "$KEY.pub.txt")"
  KEY_ARGS=(--key "$KEY")
fi

# ---- 6. export, pre-check, estimate ------------------------------------------------
step "Building your project"
lake build >&2 || die "lake build failed. Fix the errors above first."

NAME="${THEOREMS[0]}"; WORK="$OUT/$NAME"
mkdir -p "$OUT"
step "Exporting ${THEOREMS[*]} from $MODULE"
"$MARGIN" export "$MODULE" "$WORK.export.ndjson" "${THEOREMS[@]}"

step "Pre-checking (native, no proof)"
"$MARGIN" prepare ${KEY_ARGS[@]+"${KEY_ARGS[@]}"} $OPEN "$CACHE" "$WORK.export.ndjson" "$WORK.input.bin" "${THEOREMS[@]}"
"$MARGIN" check "$WORK.input.bin" | tee "$WORK.statement.txt" >&2

step "Estimating the proof size"
cycles="$("$MARGIN" execute "$WORK.input.bin" 2>&1 >/dev/null | sed -n 's/.*~\([0-9]*\) cycles.*/\1/p')"
[ -n "$cycles" ] || die "cycle estimate failed"
secs=$((cycles / CYCLES_PER_SEC))
info "$cycles cycles: roughly $(human_secs "$secs") on a 16-core CPU, about 10 GB of RAM"
mem_gb=""
if [ -r /proc/meminfo ]; then mem_gb=$(( $(awk '/MemTotal/ { print $2 }' /proc/meminfo) / 1048576 ))
elif command -v sysctl >/dev/null 2>&1; then mem_gb=$(( $(sysctl -n hw.memsize) / 1073741824 )); fi
[ -n "$mem_gb" ] && [ "$mem_gb" -lt 12 ] && warn "this machine has ${mem_gb} GB of RAM; proving needs about 10 GB"

if [ "$CHECK_ONLY" = 1 ]; then
  printf '\n%sPre-check passed.%s Run again without --check-only to prove.\n' "$G" "$N" >&2
  exit 0
fi

# ---- 7. prove ----------------------------------------------------------------------
if [ "$YES" = 0 ] && [ -t 0 ]; then
  printf '\nStart proving now? [Y/n] ' >&2; read -r ans
  case "$ans" in n*|N*) info "stopped. Your input is in $WORK.input.bin; prove later with: $MARGIN prove $WORK.input.bin $WORK.receipt"; exit 0 ;; esac
fi
step "Proving (keep this terminal open)"
"$MARGIN" prove "$WORK.input.bin" "$WORK.receipt"
step "Verifying the receipt"
"$MARGIN" verify "$WORK.receipt" >&2
rm -f "$WORK.input.bin"

printf '\n%sDone.%s Your receipt: %s\n\n' "$G" "$N" "$WORK.receipt" >&2
cat >&2 <<EOF
Next:
  - Publish $WORK.receipt. It shows the statements above and hides your proofs.
  - Anyone can verify it on the website (Verify page) or with: margin verify $NAME.receipt
  - Also publish a statement file: the theorems with \`:= by sorry\`, so others can run
    \`margin match\` against their own copy.
EOF
[ "$ANON" = 0 ] && printf '  - To claim authorship later: %s claim --note "your name" %s %s\n' "$MARGIN" "$WORK.receipt" "$KEY" >&2
[ "$ANON" = 0 ] && printf '    Keep %s safe: without it you cannot claim this receipt.\n' "$KEY" >&2
true
