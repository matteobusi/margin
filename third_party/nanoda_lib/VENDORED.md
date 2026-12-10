# Vendored nanoda_lib

- Upstream: https://github.com/ammkrn/nanoda_lib
- Commit: `0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929` (version 0.4.32)
- License: Apache-2.0 (see `LICENSE`)

## Local patches

1. `src/parser.rs` (visibility and refactoring only, no logic change):
   - `parse_export_file` is `pub`.
   - The export record types (`ExportJsonObject`, `ExportJsonVal`, `BackRef`, `IndInfo`,
     `Constructor`, `Recursor`, `RecursorRule`, `FileMeta`, ...) and their fields are `pub`.
   - `Parser::go1` is split into JSON deserialization and a new public
     `Parser::add_record`, which holds the original per-line processing unchanged.
   - The end of `parse_export_file` moved into a new public `Parser::finish`.
   This lets the guest feed typed records directly, skipping JSON text, while every
   validation step in the parser still runs. nanoda's own test suite passes.
2. `Cargo.toml`: removed the `nanoda_bin` binary target and the release/test profiles. `src/main.rs` is removed.

3. Performance changes for the zkVM (commits `6fbc078`, `2b16da1` and later; see
   `git log -- third_party/nanoda_lib`). They change cost, not results: the same
   declarations are accepted and rejected, and the guest's journals stay byte-identical on
   the benchmark inputs. The latest:
   - `src/expr_set.rs`: the expression hash-consing set (`LeanDag::exprs`) is a small
     open-addressing table instead of `IndexSet`. Same interface and the same
     insertion-order indices; each slot is one `u32` packing the index with the hash bits not used
     for the home slot, so a lookup touches one (small) table page instead of two (zkVM paging is per 1 KB page).
   - `TcCtx::alloc_expr` skips the export-file lookup for an expression that has free
     variables or a pointer into the type checker's dag (`Expr::may_equal_export_entry`):
     every export-file entry has neither, and expression equality compares all fields,
     so that lookup could only miss.
   - `src/slot_map.rs`: the expression caches (`inst`, `abstr`, `subst`) and the type
     checker's per-declaration caches (`whnf`, `infer`, `eq`, failure caches) and
     `alpha_eq`'s visited set are a
     small open-addressing map instead of `HashMap`/`HashSet`: same `get`/`insert`/`clear`
     behaviour, one page per lookup; each slot carries a generation number, and `clear`
     starts a new generation (O(1)) instead of emptying the used slots.
   - Instantiation and abstraction caches: `inst`, `abstr`, `abstr_levels` and `subst`
     keep their table between top-level calls up to 16384 slots (was 1024), so a large
     call does not rebuild it from empty; `inst_aux` answers a bound variable and
     `abstr_aux_levels` a free variable directly instead of through the cache (the same
     result the cached path computes); `inst_aux` and `mk_app` read each node once.
   - `Expr`'s stored hash is a `usize` (`ExprHash`) instead of `u64`: `hash64!` is FxHash,
     whose state is a `usize`, so no bits are lost and `get_hash` returns the same value;
     in the zkVM an `Expr` no longer needs 8-byte alignment, so the expression arrays
     are smaller.
   - `inst` memoizes whole calls with one or two substitutions per declaration
     (`ExprCache::inst_memo`, keyed by the expression and substitution pointers of the
     declaration's `TcCtx`); `inst` is a function of those arguments, so a hit returns what
     the call computes. Expressions with no loose bound variables return early, as
     `inst_aux` already did.
   - `Expr::Let` keeps `has_fvars` and `nondep` in one byte (`LetFlags`), so every
     variant fits beside a one-byte tag and `Expr` is 24 bytes instead of 28 in the zkVM
     (asserted for 32-bit targets). Equality is unchanged: two `LetFlags` are equal
     exactly when both flags are, and the hash is still computed from `nondep`.
   - `ExportFile::with_tc_and_declar` pre-sizes each declaration's expression array to the
     previous declaration's size (a hint; the lookup table is still sized by contents).

No change to the type checker's rules. Check with:

```bash
diff -r <upstream>/src third_party/nanoda_lib/src
```
