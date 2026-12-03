//! A small hash map for the expression caches, with the subset of `HashMap`'s interface
//! and the type checker's caches use (`get`, `contains`, `insert`, `clear`, `capacity`);
//! a set is a map to `()`.
//!
//! Same observable behaviour as a `HashMap`: `get` returns the value of the last `insert`
//! of an equal key since the last `clear`. Only the memory layout differs, because in the
//! zkVM every distinct 1 KB page a segment touches costs paging cycles: hashbrown keeps
//! control bytes and entries in two separate regions, so a lookup in a large table touches
//! two pages; here each slot holds its key and value, so it touches one.
//!
//! Open addressing with linear probing, at most 3/4 full.

use std::hash::{Hash, Hasher};

#[derive(Debug)]
pub(crate) struct SlotMap<K, V> {
    slots: Vec<Option<(K, V)>>,
    /// Indices of the occupied slots, so that `clear` costs as much as the entries.
    used: Vec<u32>,
    len: usize,
    /// `32 - log2(slots.len())`, for the home slot (top bits of the mixed hash).
    shift: u32,
}

impl<K: Copy + Eq + Hash, V: Copy> Default for SlotMap<K, V> {
    fn default() -> Self { Self::new() }
}

impl<K: Copy + Eq + Hash, V: Copy> SlotMap<K, V> {
    pub(crate) fn new() -> Self { Self { slots: Vec::new(), used: Vec::new(), len: 0, shift: 32 } }

    /// How many entries fit before the table grows.
    pub(crate) fn capacity(&self) -> usize { self.slots.len() / 4 * 3 }

    pub(crate) fn clear(&mut self) {
        for &i in &self.used {
            self.slots[i as usize] = None;
        }
        self.used.clear();
        self.len = 0;
    }

    #[inline(always)]
    fn home(&self, k: &K) -> usize {
        let mut h = rustc_hash::FxHasher::default();
        k.hash(&mut h);
        let h = h.finish();
        // Fibonacci hashing on the hash folded to 32 bits (FxHash's low bits are weak).
        (((h ^ (h >> 32)) as u32).wrapping_mul(0x9E37_79B9) >> self.shift) as usize
    }

    pub(crate) fn get(&self, k: &K) -> Option<&V> {
        if self.len == 0 {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut i = self.home(k);
        loop {
            match &self.slots[i] {
                None => return None,
                Some((k2, v)) if k2 == k => return Some(v),
                Some(_) => i = (i + 1) & mask,
            }
        }
    }

    pub(crate) fn contains(&self, k: &K) -> bool { self.get(k).is_some() }

    pub(crate) fn insert(&mut self, k: K, v: V) {
        if (self.len + 1) * 4 > self.slots.len() * 3 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut i = self.home(&k);
        loop {
            match &mut self.slots[i] {
                slot @ None => {
                    *slot = Some((k, v));
                    self.used.push(i as u32);
                    self.len += 1;
                    return;
                }
                Some((k2, v2)) if *k2 == k => {
                    *v2 = v;
                    return;
                }
                Some(_) => i = (i + 1) & mask,
            }
        }
    }

    fn grow(&mut self) {
        let cap = (self.slots.len() * 2).max(8);
        let old = std::mem::replace(&mut self.slots, vec![None; cap]);
        self.shift = 32 - cap.trailing_zeros();
        let mask = cap - 1;
        self.used.clear();
        for (k, v) in old.into_iter().flatten() {
            let mut i = self.home(&k);
            while self.slots[i].is_some() {
                i = (i + 1) & mask;
            }
            self.slots[i] = Some((k, v));
            self.used.push(i as u32);
        }
    }
}
