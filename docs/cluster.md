# Proving on rented GPUs

Status: the `--cluster` client is implemented; the Bento side below follows the Boundless
repository (`prover-compose.yml`, `justfile`, November 2026) and has **not yet been run
end to end with Margin**. Benchmark one GPU first (`scripts/gpu-bench.sh`).

## When to use a cluster

`margin prove` and `margin build` prove on the local CPU by default (about 8,000 cycles/s on
16 cores). For large developments, send the jobs to a cluster of NVIDIA GPUs:

```bash
margin build --cluster http://localhost:8081 --project . <env.cache> Main main.receipt thm1 thm2
```

`margin build` sends every module whose imports are done at the same time (it defaults to
one parallel job per CPU core with `--cluster`; set `--jobs N`). The cluster splits each
job into segments and proves them on all GPUs in parallel.

**Privacy.** The cluster receives the prover input, which contains your proofs. Use it
for public developments, or on machines you trust. Rented machines are run by someone
else.

## The cluster: Bento

[Bento](https://github.com/boundless-xyz/boundless/tree/main/bento) is RISC Zero's
open-source proving cluster (the one behind the Boundless market; we only use it as a
private prover). Its REST API is compatible with the Bonsai API that `margin` speaks,
including assumption receipts, which `margin build` needs for module composition.

### Head machine (one GPU machine, or a small CPU machine)

Prerequisites: Docker with the compose plugin, the NVIDIA driver and the NVIDIA Container
Toolkit (on GPU machines), and [`just`](https://github.com/casey/just).

```bash
git clone https://github.com/boundless-xyz/boundless
cd boundless
just bento            # uses prover-compose.yml: redis, rest_api (port 8081),
                      # CPU executor agents, one GPU prove agent per local GPU
docker compose -f prover-compose.yml ps   # all services healthy
curl -f http://localhost:8081/health
```

Useful settings (environment variables read by `prover-compose.yml`):

| Variable | Default | Meaning |
|---|---|---|
| `SEGMENT_SIZE` | 21 | segment size as a power of two (2^21 cycles); 20 for GPUs with less than 16 GB |
| `BENTO_EXECUTOR_COUNT` | 4 | CPU executor agents |
| `REDIS_PASSWORD` | empty | set it if Redis is reachable from other machines |

### More GPU machines

Each extra machine runs only the GPU prove agent, pointed at the head's Redis:

```bash
git clone https://github.com/boundless-xyz/boundless && cd boundless
REDIS_HOST=<head-ip> REDIS_PASSWORD=<secret> \
  docker compose -f prover-compose.yml up -d --no-deps gpu_prove_agent
```

Open port 6379 of the head only to the workers (firewall or a private network), with a
Redis password.

### Connecting margin

Do not expose port 8081 publicly: the API has no authentication. Tunnel it:

```bash
ssh -N -L 8081:localhost:8081 user@<head-ip> &
margin build --cluster http://localhost:8081 ...
```

`margin` passes `$MARGIN_CLUSTER_KEY` (default `margin`) as the API key; Bento ignores it.

## Measured GPU speed

`scripts/gpu-bench.sh` on rented GPUs (2026-11-26, checker v0.0.1, both about $0.50/h):

| Input | Cycles (padded) | RTX 5090 | RTX 4090 | 16-core CPU (VM) |
|---|---|---|---|---|
| `double_comm` (core Lean) | 19.9 M | 23.8 s (838 k/s) | 33.6 s (594 k/s) | ~40 min |
| `infinitely_many_primes` (Mathlib) | 30.5 M | 36.6 s (832 k/s) | 52.2 s (584 k/s) | 61 min |

About 835,000 cycles per second per 5090 (1.4 times a 4090 at the same rental price,
about 100 times the CPU). Prefer 5090s.

Later runs (checker at `fa69f39`, image `38b5affa…`, cycles from the cheaper guest):

| Input | Segment | Cycles (padded) | GPU | Time | Cycles/s |
|---|---|---|---|---|---|
| core module A | 2^20 | 48.2 M | AMD MI210 (ROCm) | 47.8 s | 1.01 M |
| grh-compact sample A | 2^20 | 668 M | AMD MI210 (ROCm) | 679 s | 0.98 M |
| grh-compact sample A | 2^21 | 564 M | AMD MI210 (ROCm) | 511 s | 1.10 M |
| compose/A (old guest) | 2^20 / 2^21 / 2^22 | 56.6 M → 43 M | H100 | 123 / 96 / 82 s | ~0.45-0.5 M |

Both MI210 receipts of sample A verify with the standard verifier. CUDA builds pick the
segment size from the machine: 2^22 when every GPU has 40 GB or more and the host has
60 GB of RAM or more, 2^20 below 16 GB of GPU memory, 2^21 otherwise (CPU builds: 2^20).
`margin` prints its choice; set `MARGIN_SEGMENT_PO2` to override it. 2^22 needs more than
26 GB of host RAM with this prover (killed on the 31 GB test VM).

## AMD GPUs (ROCm, experimental)

Upstream RISC Zero accelerates only CUDA and Metal. The
[hemilabs/risc0](https://github.com/hemilabs/risc0) fork (`release-3.1`) adds ROCm and
produces ordinary RISC Zero 3.1 receipts: same image ID, verified by the unmodified
verifier. Build recipe (tested on an MI210, gfx90a, ROCm 6.4.1):

1. Clone the fork at `release-3.1` (tested at `eb847a1`) and fetch its Git LFS files
   (`circuit/recursion-zkrs/src/zkrs.tar.xz`, `circuit/recursion-control-zkrs/src/zkrs.tar.xz`).
2. If your Cargo uses the new build-directory layout (`target/release/build/<crate>/<hash>`),
   apply `docs/rocm-groth16-sys-layout.patch` to the fork (its build script looks for
   `blst` in the old layout).
3. In `zkvm/Cargo.toml`, `[patch.crates-io]` every `risc0-*` crate to the fork and `sppark` to
   `hemilabs/risc0-sppark` rev `5f68eb3e`; in `zkvm/host/Cargo.toml` add
   `rocm = ["risc0-zkvm/rocm"]`.
4. Build:

   ```bash
   export RISC0_HIP_ARCH=gfx90a PROTOC=<protoc 29+> PATH=/opt/rocm/bin:$PATH
   # -DNDEBUG -mprintf-kind=buffered: needed when the GPU has no PCIe atomics (typical in
   # VMs with GPU passthrough); otherwise every kernel with a device printf/assert fails
   # with "the operation cannot be performed in the present state".
   # --gcc-install-dir: only if clang picks a GCC without C++ headers ('cmath' not found).
   export HIPCC_COMPILE_FLAGS_APPEND="-DNDEBUG -mprintf-kind=buffered --gcc-install-dir=/usr/lib/gcc/x86_64-linux-gnu/13"
   MARGIN_PREBUILT_GUEST=margin-guest.bin cargo build --release -p margin-host --features kernel-nanoda,rocm
   ```

   If you change these flags after a build, `cargo clean -p` the `sppark` and `risc0-*-sys`
   crates: not all of them rebuild on their own. `AMD_LOG_LEVEL=1` shows the HIP runtime's
   errors ("Pcie atomics not enabled, hostcall not supported" is the PCIe-atomics case).

## Cost estimate

Run `margin build --check-only` first: it checks every module natively and writes each
module's prover input to the cache. `margin execute <cache>/<key>/input.bin` gives the
exact cycle count of a module without proving (`--cycles` sums them for you); divide the
total by about 835,000 cycles per second per RTX 5090 (590,000 per 4090).

Full GRH formalisation (grh-compact, 972 modules, checker at `2d528e2`, `margin build
--check-only` with per-module `margin execute`, 2026-12-03): **10.02 T cycles padded at 2^20**
(largest module 326 G, final composition 36 M). From sample A's ratios, about 6.0 T are the
checker's own instructions and about 8.2 T would be proved at 2^21. The cost is spread out:
the top 10 modules are 17%, the top 100 are 52%. At 2^20 that is about 3,300 hours of 5090
time, or 2,650 MI210-hours; the native check-only build took 43 h on the 16-core VM
(13.7 GB peak).

The checker after the 2026-12-03 nanoda layout changes (packed-slot expression table and
caches, skipped export lookups; see `third_party/nanoda_lib/VENDORED.md`), proved cycles
of one checking-heavy GRH module (2.5 G before): 2.01 G at 2^20, 1.61 G at 2^21, 1.36 G at
2^22 (-46% overall). Paging is about half of the proved cycles at 2^20 on such modules, so
larger segments pay off: use 2^22 where the GPU (40 GB or more) and host RAM allow.
grh-compact sample B (two theorems, 1,572 declarations): 124.1 G cycles at 2^20 before,
87.1 G after (-30%; checker's own instructions 59.6 G -> 43.7 G), journal byte-identical.

With the expression table's slots packed into 32 bits (2026-12-04, release 0.0.3): the GRH
module 1.89 G at 2^20 and 1.30 G at 2^22; sample B 81.6 G at 2^20 (-34% from 124.1 G);
journals byte-identical.

Release 0.0.4 (packed interner index for declaration loading): the GRH module 1.82 G at
2^20, 1.50 G at 2^21, 1.30 G at 2^22; sample B 81.4 G at 2^20; journals byte-identical.

Release 0.0.6 (statement cone: one reusable constant scanner, hashed encoder table): the
Heyting final run 423 M -> 321 M cycles (265 -> 203 segments at 2^21, 507 s -> 390 s on
the MI210); module runs about 1% fewer; journals byte-identical.

Release 0.0.7 (nanoda: instantiation memo, 24-byte `Expr`, generation-stamped caches): the
30 Heyting modules 4.99 G -> 4.52 G user cycles, the largest 1.47 G -> 1.30 G with paging
(2^21); journals byte-identical.
