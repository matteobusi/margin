//! Hash-consing set for expressions, with the subset of `IndexSet`'s interface nanoda uses.
//!
//! Same observable behaviour as `IndexSet<Expr, UniqueHasher>`: indices are assigned in
//! insertion order, and `get_index_of` finds an index only for an entry that is equal (by
//! `Expr`'s derived `PartialEq`) to the query. Only the memory layout differs, because in
//! the zkVM every distinct 1 KB page a segment touches costs paging cycles:
//!
//! - `IndexSet` keeps a hashbrown table of control bytes and a separate array of indices,
//!   so a successful lookup touches three unrelated pages (control byte, index, entry).
//! - Here each slot is one `u64` holding the index and the (32-bit) hash, so a lookup
//!   touches the slot's page and, only when the hash bits match, the entry's page.
//!
//! Open addressing with linear probing, at most 3/4 full.

use crate::expr::Expr;

/// Empty slot. Occupied slots hold `(tag << 32) | (index + 1)`, never 0.
const EMPTY: u64 = 0;

#[derive(Debug)]
pub(crate) struct ExprSet<'a> {
    entries: Vec<Expr<'a>>,
    slots: Vec<u64>,
    /// `slots.len() - 1` (`slots.len()` is a power of two), or 0 before the first insert.
    mask: usize,
    /// `32 - log2(slots.len())`: the home slot is the top bits of the mixed hash.
    shift: u32,
}

/// The expression's hash folded to 32 bits (in the zkVM, nanoda's hashes have only 32).
#[inline(always)]
fn tag(e: &Expr<'_>) -> u32 {
    let h = e.get_hash();
    (h ^ (h >> 32)) as u32
}

/// Home slot: Fibonacci hashing (FxHash's low bits are weak).
#[inline(always)]
fn home(t: u32, shift: u32) -> usize { (t.wrapping_mul(0x9E37_79B9) >> shift) as usize }

impl<'a> ExprSet<'a> {
    pub(crate) fn new() -> Self { Self { entries: Vec::new(), slots: Vec::new(), mask: 0, shift: 32 } }

    pub(crate) fn len(&self) -> usize { self.entries.len() }

    pub(crate) fn get_index(&self, idx: usize) -> Option<&Expr<'a>> { self.entries.get(idx) }

    /// Room for `additional` more entries in the entry array only (the slot table, which
    /// lookups probe, stays sized by the actual contents).
    pub(crate) fn reserve_entries(&mut self, additional: usize) { self.entries.reserve(additional); }

    /// Room for `additional` more entries without growing.
    pub(crate) fn reserve(&mut self, additional: usize) {
        let need = self.entries.len() + additional;
        self.entries.reserve(additional);
        if need * 4 > self.slots.len() * 3 {
            self.rebuild((need * 4 / 3 + 1).next_power_of_two().max(16));
        }
    }

    pub(crate) fn get_index_of(&self, e: &Expr<'a>) -> Option<usize> {
        if self.slots.is_empty() {
            return None;
        }
        let t = tag(e) as u64;
        let mut i = home(t as u32, self.shift);
        loop {
            let s = self.slots[i];
            if s == EMPTY {
                return None;
            }
            if s >> 32 == t {
                let idx = (s as u32 as usize) - 1;
                if self.entries[idx] == *e {
                    return Some(idx);
                }
            }
            i = (i + 1) & self.mask;
        }
    }

    /// The index of `e`, inserting it if absent; the flag says whether it was inserted.
    pub(crate) fn insert_full(&mut self, e: Expr<'a>) -> (usize, bool) {
        if (self.entries.len() + 1) * 4 > self.slots.len() * 3 {
            self.rebuild((self.slots.len() * 2).max(16));
        }
        let t = tag(&e) as u64;
        let mut i = home(t as u32, self.shift);
        loop {
            let s = self.slots[i];
            if s == EMPTY {
                let idx = self.entries.len();
                let stored = u32::try_from(idx + 1).expect("expression set index exceeds u32");
                self.slots[i] = (t << 32) | stored as u64;
                self.entries.push(e);
                return (idx, true);
            }
            if s >> 32 == t {
                let idx = (s as u32 as usize) - 1;
                if self.entries[idx] == e {
                    return (idx, false);
                }
            }
            i = (i + 1) & self.mask;
        }
    }

    /// Re-insert every entry into `cap` slots (a power of two, at most 3/4 full).
    fn rebuild(&mut self, cap: usize) {
        debug_assert!(cap.is_power_of_two() && cap * 3 >= self.entries.len() * 4);
        self.slots = vec![EMPTY; cap];
        self.mask = cap - 1;
        self.shift = 32 - cap.trailing_zeros();
        for (idx, e) in self.entries.iter().enumerate() {
            let t = tag(e);
            let mut i = home(t, self.shift);
            while self.slots[i] != EMPTY {
                i = (i + 1) & self.mask;
            }
            self.slots[i] = ((t as u64) << 32) | (idx as u64 + 1);
        }
    }
}
