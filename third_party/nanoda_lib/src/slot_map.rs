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
    /// `(generation, key, value)`: a slot holds an entry only if its generation is `gen`, so
    /// `clear` starts a new generation instead of emptying slots one by one.
    slots: Vec<(u32, K, V)>,
    gen: u32,
    len: usize,
    /// `32 - log2(slots.len())`, for the home slot (top bits of the mixed hash).
    shift: u32,
}

impl<K: Copy + Eq + Hash + Default, V: Copy + Default> Default for SlotMap<K, V> {
    fn default() -> Self { Self::new() }
}

impl<K: Copy + Eq + Hash + Default, V: Copy + Default> SlotMap<K, V> {
    pub(crate) fn new() -> Self { Self { slots: Vec::new(), gen: 1, len: 0, shift: 32 } }

    /// How many entries fit before the table grows.
    pub(crate) fn capacity(&self) -> usize { self.slots.len() / 4 * 3 }

    pub(crate) fn clear(&mut self) {
        self.len = 0;
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 {
            // Generation 0 marks never-used slots: empty every slot and restart at 1.
            for s in &mut self.slots {
                s.0 = 0;
            }
            self.gen = 1;
        }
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
            let (g, k2, v) = &self.slots[i];
            if *g != self.gen {
                return None;
            }
            if k2 == k {
                return Some(v);
            }
            i = (i + 1) & mask;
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
            let gen = self.gen;
            let slot = &mut self.slots[i];
            if slot.0 != gen {
                *slot = (gen, k, v);
                self.len += 1;
                return;
            }
            if slot.1 == k {
                slot.2 = v;
                return;
            }
            i = (i + 1) & mask;
        }
    }

    fn grow(&mut self) {
        let cap = (self.slots.len() * 2).max(8);
        let old = std::mem::replace(&mut self.slots, vec![(0, K::default(), V::default()); cap]);
        self.shift = 32 - cap.trailing_zeros();
        let mask = cap - 1;
        let gen = self.gen;
        for (g, k, v) in old {
            if g != gen {
                continue;
            }
            let mut i = self.home(&k);
            while self.slots[i].0 == gen {
                i = (i + 1) & mask;
            }
            self.slots[i] = (gen, k, v);
        }
    }
}
