/-
# Formats: unambiguous encodings

A `Codec α` encodes values of `α` as bytes so that an encoding, followed by anything, can
be read back in only one way (`Codec.unamb`). This is what a parser of untrusted bytes
needs: it accepts exactly `enc a ++ rest`, and `a` and `rest` are determined. It implies
that `enc` is injective (`Codec.inj`), which is what hashing needs.

Primitives:

| Type | Encoding |
|---|---|
| `UInt8` | the byte |
| `Bool` | `0x00` or `0x01` |
| `UInt32` | 4 bytes, little-endian (`u32`) |
| `Fixed n` | `n` bytes, as they are (digests: `Fixed 32`) |
| `ℕ` | unsigned LEB128, shortest form (`uvar`) |
| `String` | `uvar` byte length, then UTF-8 (`str`) |
| `List α` | `uvar` count, then the elements (`list`) |
| `α × β` | `α`, then `β` |
| `Option α` | `0x00`, or `0x01` then `α` |
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace MarginModel.Formats

/-- Bytes. -/
abbrev Bytes := List UInt8

/-- An encoding that reads back in one way only. -/
class Codec (α : Type) where
  enc : α → Bytes
  unamb : ∀ {a a' : α} {r r' : Bytes}, enc a ++ r = enc a' ++ r' → a = a' ∧ r = r'

export Codec (enc)

@[simp] theorem enc_append_eq {α} [Codec α] {a a' : α} {r r' : Bytes} :
    enc a ++ r = enc a' ++ r' ↔ a = a' ∧ r = r' :=
  ⟨Codec.unamb, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩

/-- The same, with more after `r` (how simp meets a sequence of fields). -/
@[simp] theorem enc_append_eq' {α} [Codec α] {a a' : α} {r r' s : Bytes} :
    enc a ++ r ++ s = enc a' ++ r' ↔ a = a' ∧ r ++ s = r' := by
  rw [List.append_assoc]; exact enc_append_eq

@[simp] theorem enc_eq {α} [Codec α] {a a' : α} : enc a = enc a' ↔ a = a' :=
  ⟨fun h ↦ (Codec.unamb (r := []) (r' := []) (by simpa using h)).1, fun h ↦ h ▸ rfl⟩

theorem Codec.inj {α} [Codec α] {a a' : α} (h : enc a = enc a') : a = a' :=
  (Codec.unamb (r := []) (r' := []) (by simpa using h)).1

/-! ## Canonical values

Some fields are sets, encoded as lists in a fixed order. A parser accepts exactly the
encodings of canonical values (`Parses`): anything else is refused, not normalized. -/

/-- Byte strings in lexicographic order, a proper prefix first. -/
def BytesLt (x y : Bytes) : Prop := List.Lex (· < ·) x y

/-- Strictly increasing by `key` (so with no duplicates). -/
def StrictlySorted {α} (key : α → Bytes) (l : List α) : Prop :=
  l.Pairwise fun a b ↦ BytesLt (key a) (key b)

/-- What a parser must do: read `b` as `a`, with `r` left, exactly when `a` is canonical and
`b = enc a ++ r` (by `Codec.unamb`, `a` and `r` are then unique). -/
def Parses {α} [Codec α] (canonical : α → Prop) (b : Bytes) (a : α) (r : Bytes) : Prop :=
  canonical a ∧ b = enc a ++ r

/-! ## Primitives -/

instance : Codec UInt8 where
  enc b := [b]
  unamb h := by simpa using h

instance : Codec Bool where
  enc b := [if b then 1 else 0]
  unamb {a a' r r'} h := by cases a <;> cases a' <;> simp_all

/-- `n` bytes. -/
def Fixed (n : ℕ) := { l : Bytes // l.length = n }

instance (n : ℕ) : DecidableEq (Fixed n) := inferInstanceAs (DecidableEq { l : Bytes // l.length = n })

instance (n : ℕ) : Codec (Fixed n) where
  enc x := x.1
  unamb {a a' r r'} h := by
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [a.2, a'.2])
    exact ⟨Subtype.ext h1, h2⟩

/-- A SHA-256 digest. -/
abbrev Digest := Fixed 32

/-- `u32`: 4 bytes, little-endian. -/
def u32 (x : UInt32) : Bytes :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]

instance : Codec UInt32 where
  enc := u32
  unamb {a a' r r'} h := by
    simp only [u32, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨h0, h1, h2, h3, rfl⟩ := h
    refine ⟨UInt32.toNat_inj.mp ?_, rfl⟩
    rw [← UInt8.toNat_inj] at h0 h1 h2 h3
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      at h0 h1 h2 h3
    have := a.toNat_lt; have := a'.toNat_lt
    norm_num at h0 h1 h2 h3 ⊢
    omega

/-- `uvar`: unsigned LEB128, shortest form. Seven bits per byte, low bits first; the top
bit says another byte follows. -/
def uvar (n : ℕ) : Bytes :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: uvar (n / 128)
termination_by n
decreasing_by omega

theorem toUInt8_inj {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : a.toUInt8 = b.toUInt8) :
    a = b := by
  have := congrArg UInt8.toNat h
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] at this
  omega

theorem uvar_unamb (n : ℕ) : ∀ {n' : ℕ} {r r' : Bytes},
    uvar n ++ r = uvar n' ++ r' → n = n' ∧ r = r' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro n' r r' h
  rw [uvar.eq_1 n, uvar.eq_1 n'] at h
  by_cases hn : n < 128 <;> by_cases hn' : n' < 128 <;>
    simp only [hn, hn', ite_true, ite_false, List.cons_append, List.nil_append,
      List.cons.injEq] at h
  · exact ⟨toUInt8_inj (by omega) (by omega) h.1, h.2⟩
  · have := toUInt8_inj (by omega) (by omega) h.1; omega
  · have := toUInt8_inj (by omega) (by omega) h.1; omega
  · have h1 := toUInt8_inj (by omega) (by omega) h.1
    obtain ⟨h2, rfl⟩ := ih (n / 128) (by omega) h.2
    exact ⟨by omega, rfl⟩

instance : Codec ℕ where
  enc := uvar
  unamb := uvar_unamb _

/-- The UTF-8 bytes of a string. -/
def utf8 (s : String) : Bytes := s.toUTF8.data.toList

theorem utf8_inj {s t : String} (h : utf8 s = utf8 t) : s = t := by
  have : s.toUTF8 = t.toUTF8 := by
    cases hs : s.toUTF8; cases ht : t.toUTF8
    simp only [utf8, hs, ht] at h
    rw [Array.toList_inj.mp h]
  simpa [String.fromUTF8Lossy_toByteArray] using congrArg String.fromUTF8Lossy this

/-- `str`: the UTF-8 byte length, then the bytes. -/
instance : Codec String where
  enc s := uvar (utf8 s).length ++ utf8 s
  unamb {a a' r r'} h := by
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨hl, h⟩ := uvar_unamb _ h
    obtain ⟨h1, h2⟩ := List.append_inj h hl
    exact ⟨utf8_inj h1, h2⟩

/-! ## Combinators -/

instance {α β} [Codec α] [Codec β] : Codec (α × β) where
  enc p := enc p.1 ++ enc p.2
  unamb {a a' r r'} h := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := a'
    simp_all

instance {α} [Codec α] : Codec (Option α) where
  enc | none => [0] | some a => 1 :: enc a
  unamb {a a' r r'} h := by
    cases a <;> cases a' <;> simp_all

/-- The elements, one after the other (no count). -/
def encAll {α} [Codec α] : List α → Bytes
  | [] => []
  | a :: l => enc a ++ encAll l

theorem encAll_unamb {α} [Codec α] : ∀ {l l' : List α} {r r' : Bytes},
    l.length = l'.length → encAll l ++ r = encAll l' ++ r' → l = l' ∧ r = r'
  | [], [], _, _, _, h => by simpa [encAll] using h
  | a :: l, a' :: l', _, _, hl, h => by
    simp only [encAll, List.append_assoc, enc_append_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := encAll_unamb (by simpa using hl) h
    exact ⟨rfl, rfl⟩

/-- `list`: the count, then the elements. -/
instance {α} [Codec α] : Codec (List α) where
  enc l := uvar l.length ++ encAll l
  unamb {a a' r r'} h := by
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨hl, h⟩ := uvar_unamb _ h
    exact encAll_unamb hl h

/-! ## Proof helpers -/

/-- From an unambiguity proof to the rewrite simp uses. -/
theorem iff_of {α} {f : α → Bytes} {a : α}
    (h : ∀ {a' : α} {r r' : Bytes}, f a ++ r = f a' ++ r' → a = a' ∧ r = r')
    {a' : α} {r r' : Bytes} : f a ++ r = f a' ++ r' ↔ a = a' ∧ r = r' :=
  ⟨h, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩

/-- The rewrites that peel one field off both sides of an equation of encodings. -/
macro "peel" : tactic => `(tactic| simp (config := { decide := true }) only [List.cons_append, List.nil_append,
  List.append_assoc, List.cons.injEq, enc_append_eq, reduceCtorEq, false_and, and_false,
  true_and, and_true, Nat.reduceEqDiff] at *)

end MarginModel.Formats
