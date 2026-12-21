//! The only loops over lists: every other function says what it checks of each element.
use crate::host::Host;
use alloc::vec::Vec;

/// Whether `f` holds of every element.
pub fn all<T, F: Fn(&T) -> bool>(l: &[T], f: F) -> bool {
    let mut i = 0;
    while i < l.len() {
        if !f(&l[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `f` holds of some element.
pub fn any<T, F: Fn(&T) -> bool>(l: &[T], f: F) -> bool {
    let mut i = 0;
    while i < l.len() {
        if f(&l[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `f` holds of every element and the elements before it.
pub fn all_prefix<T, F: Fn(&[T], &T) -> bool>(l: &[T], f: F) -> bool {
    let mut i = 0;
    while i < l.len() {
        if !f(&l[..i], &l[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `f` holds of every index below `n`.
pub fn all_below<F: Fn(usize) -> bool>(n: usize, f: F) -> bool {
    let mut i = 0;
    while i < n {
        if !f(i) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `f` holds of some index below `n`.
pub fn any_below<F: Fn(usize) -> bool>(n: usize, f: F) -> bool {
    let mut i = 0;
    while i < n {
        if f(i) {
            return true;
        }
        i += 1;
    }
    false
}

/// `f` of each index and element, in order.
pub fn map<T, U, F: Fn(usize, &T) -> U>(l: &[T], f: F) -> Vec<U> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < l.len() {
        out.push(f(i, &l[i]));
        i += 1;
    }
    out
}

/// Whether `x` is one of `l`.
pub fn mem<H: Host>(x: &H::Name, l: &[H::Name]) -> bool {
    any(l, |y| H::name_eq(x, y))
}

/// Whether every name of `a` is in `b`.
pub fn subset<H: Host>(a: &[H::Name], b: &[H::Name]) -> bool {
    all(a, |x| mem::<H>(x, b))
}

/// Whether `a` and `b` are the same list.
pub fn same<H: Host>(a: &[H::Name], b: &[H::Name]) -> bool {
    a.len() == b.len() && all_below(a.len(), |i| H::name_eq(&a[i], &b[i]))
}

/// Whether the digests `l` are strictly increasing.
pub fn increasing<H: Host>(l: &[H::Digest]) -> bool {
    all_prefix(l, |before, x| all(before, |y| H::digest_lt(*y, *x)))
}

/// Whether kernel `k` is one of `l`.
pub fn has_kernel<H: Host>(k: &H::Kernel, l: &[H::Kernel]) -> bool {
    any(l, |x| H::kernel_eq(k, x))
}
