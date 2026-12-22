/-
# Proofs: the real host is correct

`real_correct`: the host of `core/src/real.rs` meets `Correct` and `Says`, if the inputs
hashed do not collide (A5) and the outside says only what is there (A1, A2).
-/
module

public import MarginCore.Real.Host
public import MarginCore.Hashing
public import MarginCore.Proofs.Syntax
public import Mathlib.Data.List.Lex

@[expose] public noncomputable section

namespace MarginCore

open Aeneas Aeneas.Std Result ControlFlow StrandsLean
open MarginModel hiding Input Opening Source Journal
open MarginModel.Formats
open margin_core

/-! ## Order -/

/-- `a` comes before `b`: byte by byte, a proper prefix first. -/
def Before (a b : Bytes) : Prop := a.map UInt8.toNat < b.map UInt8.toNat

theorem byte_toNat (x : Std.U8) : (byte x).toNat = x.val := by
  simp only [byte, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem cons_before {x y : UInt8} {a b : Bytes} :
    Before (x :: a) (y :: b) ↔ x.toNat < y.toNat ∨ x.toNat = y.toNat ∧ Before a b := by
  simp only [Before, List.map_cons]
  exact List.cons_lt_cons_iff

/-- `bytes_lt` is the order of byte strings. -/
theorem bytes_lt_ok {a b : Slice Std.U8} (h : real.bytes_lt a b = ok true) :
    Before (toBytes a.val) (toBytes b.val) := by
  have key : ∀ (k : ℕ) (i : Usize), a.val.length - i.val = k → i.val ≤ a.val.length →
      i.val ≤ b.val.length → loop (real.bytes_lt_loop.body a b) i = ok true →
      Before (toBytes (a.val.drop i.val)) (toBytes (b.val.drop i.val)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro i hk hia hib h
    rw [loop_step] at h
    by_cases ha : i.val < a.val.length <;> by_cases hb : i.val < b.val.length
    · have h1 : i < Slice.len a := by scalar_tac
      have h2 : i < Slice.len b := by scalar_tac
      obtain ⟨j, hj, hjv⟩ := succ_ok (i := i) (n := Slice.len a) (by scalar_tac)
      rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]
      simp only [toBytes, List.map_cons]
      rw [cons_before, byte_toNat, byte_toNat]
      simp only [real.bytes_lt_loop.body, h1, h2, ↓reduceIte, bind_eq_ok, index_ok,
        List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.some.injEq,
        exists_eq_left'] at h
      rcases h with h | ⟨y, h, h'⟩ <;> split at h
      · exact .inl (by scalar_tac)
      · split at h <;> simp [bind_eq_ok] at h
      · simp at h
      · split at h
        · simp at h
        · simp only [hj, Std.bind_ok, ok_eq_ok, ControlFlow.cont.injEq] at h
          subst h
          refine .inr ⟨by scalar_tac, ?_⟩
          have := ih _ (by omega) j rfl (by omega) (by omega) h'
          rwa [hjv] at this
    · have h1 : i < Slice.len a := by scalar_tac
      have h2 : ¬ i < Slice.len b := by scalar_tac
      have h3 : ¬ b.val.length > a.val.length := by omega
      simp [real.bytes_lt_loop.body, h1, h2] at h
      omega
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_getElem_cons hb]
      exact List.nil_lt_cons _ _
    · have h1 : ¬ i < Slice.len a := by scalar_tac
      simp [real.bytes_lt_loop.body, h1] at h
      omega
  simpa using key _ 0#usize rfl (by simp) (by simp) h

/-- A digest as a number, high byte first. -/
def number : Bytes → ℕ
  | [] => 0
  | b :: l => b.toNat * 256 ^ l.length + number l

theorem number_lt (l : Bytes) : number l < 256 ^ l.length := by
  induction l with
  | nil => simp [number]
  | cons b l ih =>
    have := b.toNat_lt
    simp only [number, List.length_cons, pow_succ]
    nlinarith

theorem number_mono : ∀ {a b : Bytes}, a.length = b.length → Before a b → number a < number b
  | [], [], _, h => absurd h (lt_irrefl _)
  | x :: a, y :: b, hl, h => by
    have hl : a.length = b.length := by simpa using hl
    have ha := number_lt a
    rw [cons_before] at h
    simp only [number, hl] at ha ⊢
    rcases h with h | ⟨he, h⟩
    · have : x.toNat + 1 ≤ y.toNat := h
      nlinarith [Nat.zero_le (number b)]
    · have := number_mono hl h
      rw [he]; omega

theorem number_inj {a b : Bytes} (hl : a.length = b.length) (h : number a = number b) : a = b := by
  rcases lt_trichotomy (a.map UInt8.toNat) (b.map UInt8.toNat) with h' | h' | h'
  · exact absurd h (number_mono hl h').ne
  · exact List.map_injective_iff.2 (fun _ _ ↦ UInt8.toNat_inj.1) h'
  · exact absurd h (number_mono hl.symm h').ne'

def num (d : D32) : ℕ := number (toBytes d.val)

theorem num_inj : Function.Injective num := fun a b h ↦
  array_val_inj (toBytes_inj (number_inj (by simp) h))

/-! ## Hash inputs -/

/-- The digest of the core with the bytes of `d`. -/
def ofDg (d : Digest) : D32 := .from (d.1.map ofByte) (by simp [d.2])

@[simp] theorem dg_ofDg (d : Digest) : dg (ofDg d) = d := by
  apply Subtype.ext
  show toBytes (Std.Array.from (d.1.map ofByte) _).val = d.1
  rw [Std.Array.from_val, toBytes, List.map_map]
  exact List.map_id'' (fun b ↦ byte_ofByte b) _

theorem eq_ofDg {r : D32} {d : Digest} (h : dg r = d) : r = ofDg d := dg_inj (by simp [h])

section Inputs

variable (sha : Bytes → Digest)

/-- The bytes hashed for an input: its domain, and its fields. -/
def outer : HashInput ce.Name ce.Decl D32 → String × Bytes
  | .empty => ("ce1/empty", [])
  | .node a b => ("ce1/node", enc (dg a) ++ enc (dg b))
  | .nameOf n => ("ce1/name", enc n)
  | .leafSalt s i => ("ce1/leaf-salt", enc (dg s) ++ enc (UInt32.ofNat i))
  | .privLeaf s e ax => ("ce1/leaf/private", enc (dg s) ++ enc (nameHash sha (key e)) ++
      enc (declHash sha e) ++ enc (axiomsHash sha ax))
  | .pubLeaf e ax => ("ce1/leaf/public", enc (nameHash sha (key e)) ++ enc (declHash sha e) ++
      enc (axiomsHash sha ax))
  | .decl d => ("ce1/decl", enc d)
  | .envDecl h x ax ns => ("ce1/leaf/env-decl", enc (nameHash sha (key h)) ++ enc (declHash sha h) ++
      enc (dg x) ++ enc (axiomsHash sha ax) ++ enc (namesHash sha ns))
  | .envName a b => ("ce1/leaf/env-name", enc (dg a) ++ enc (dg b))
  | .envRoot a n b m => ("ce1/env-root", enc (dg a) ++ enc n ++ enc (dg b) ++ enc m)

/-- The hash of an input. -/
def hashFn (x : HashInput ce.Name ce.Decl D32) : D32 := ofDg (hashOf sha (outer sha x).1 (outer sha x).2)

/-- The bytes hashed inside an input. -/
def inner : HashInput ce.Name ce.Decl D32 → Set Bytes
  | .privLeaf _ e ax | .pubLeaf e ax => {hashIn "ce1/decl" (enc e), hashIn "ce1/axioms" (enc ax)}
  | .envDecl h _ ax ns =>
    {hashIn "ce1/decl" (enc h), hashIn "ce1/axioms" (enc ax), hashIn "ce1/names" (enc ns)}
  | _ => ∅

/-- The inputs whose bytes are all in `B`. (A leaf's index is a `u32`.) -/
def usedIn (B : Set Bytes) : Set (HashInput ce.Name ce.Decl D32) :=
  {x | hashIn (outer sha x).1 (outer sha x).2 ∈ B ∧ inner x ⊆ B ∧
    ∀ s i, x = .leafSalt s i → i < 2 ^ 32}

/-- The formats' hashes of these inputs are the formats' functions. -/
example (a b : D32) : dg (hashFn sha (.node a b)) = node sha (dg a) (dg b) := by simp [hashFn, outer, node]
example (e : ce.Decl) (ax : List ce.Name) :
    dg (hashFn sha (.pubLeaf e ax)) = leafHash sha (.pub ⟨e, ax⟩) := by simp [hashFn, outer, leafHash]
example (s : D32) (e : ce.Decl) (ax : List ce.Name) :
    dg (hashFn sha (.privLeaf s e ax)) = leafHash sha (.priv ⟨dg s, e, ax⟩) := by
  simp [hashFn, outer, leafHash]
example (d : ce.Decl) (ax : List ce.Name) :
    dg (hashFn sha (.envDecl (header d) (hashFn sha (.decl d)) ax (DeclForm.names d))) =
      envDeclLeaf sha d ax := by
  simp [hashFn, outer, envDeclLeaf, declHash, DeclForm.key_header]

variable {sha} {B : Set Bytes}

theorem inner_eq {α} [Codec α] {d : String} {a b : α} (hB : ¬ CollisionIn sha B)
    (ha : hashIn d (enc a) ∈ B) (hb : hashIn d (enc b) ∈ B)
    (h : hashOf sha d (enc a) = hashOf sha d (enc b)) : a = b :=
  (hashOf_enc_inj h).resolve_right fun hc ↦ hB (hc.of_pair ha hb)

/-- **No collision of bytes, no collision of inputs.** -/
theorem hashFn_inj (hB : ¬ CollisionIn sha B) : Set.InjOn (hashFn sha) (usedIn sha B) := by
  intro x ⟨hx, hx', hxs⟩ y ⟨hy, hy', hys⟩ h
  have h := congrArg dg h
  simp only [hashFn, dg_ofDg] at h
  obtain ⟨h1, h2⟩ := (hashOf_eq h).resolve_right fun hc ↦ hB (hc.of_pair hx hy)
  cases x <;> cases y <;> simp only [outer] at h1 h2 <;> first | exact absurd h1 (by decide) | skip
  · rfl
  · simp only [enc_append_eq, enc_eq, dg_inj.eq_iff] at h2; simp [h2]
  · simp only [enc_eq] at h2; simp [h2]
  · simp only [enc_append_eq, enc_eq, dg_inj.eq_iff] at h2
    have hi := hxs _ _ rfl; have hj := hys _ _ rfl
    have := congrArg UInt32.toNat h2.2
    simp only [UInt32.toNat_ofNat'] at this
    simp only [HashInput.leafSalt.injEq]; exact ⟨h2.1, by omega⟩
  · simp only [inner, Set.insert_subset_iff, Set.singleton_subset_iff] at hx' hy'
    simp only [List.append_assoc, enc_append_eq, enc_eq, dg_inj.eq_iff] at h2
    simp only [HashInput.privLeaf.injEq]
    exact ⟨h2.1, inner_eq hB hx'.1 hy'.1 h2.2.2.1, inner_eq hB hx'.2 hy'.2 h2.2.2.2⟩
  · simp only [inner, Set.insert_subset_iff, Set.singleton_subset_iff] at hx' hy'
    simp only [List.append_assoc, enc_append_eq, enc_eq] at h2
    simp only [HashInput.pubLeaf.injEq]
    exact ⟨inner_eq hB hx'.1 hy'.1 h2.2.1, inner_eq hB hx'.2 hy'.2 h2.2.2⟩
  · simp only [enc_eq] at h2; simp [h2]
  · simp only [inner, Set.insert_subset_iff, Set.singleton_subset_iff] at hx' hy'
    simp only [List.append_assoc, enc_append_eq, enc_eq, dg_inj.eq_iff] at h2
    simp only [HashInput.envDecl.injEq]
    exact ⟨inner_eq hB hx'.1 hy'.1 h2.2.1, h2.2.2.1, inner_eq hB hx'.2.1 hy'.2.1 h2.2.2.2.1,
      inner_eq hB hx'.2.2 hy'.2.2 h2.2.2.2.2⟩
  · simp only [enc_append_eq, enc_eq, dg_inj.eq_iff] at h2; simp [h2]
  · simp only [List.append_assoc, enc_append_eq, enc_eq, dg_inj.eq_iff] at h2; simp [h2]

end Inputs

/-! ## The hash functions -/

variable {S : Type} {O : real.Outside S} {sha : Bytes → Digest} {B : Set Bytes}

theorem domain_ok {s : Slice Std.U8} {x : alloc.vec.Vec Std.U8} (h : real.domain s = ok x)
    (t : String) (ht : toBytes s.val = utf8 t := by decide +kernel) : toBytes x.val = enc t := by
  unfold real.domain at h
  have := bytes_adds h
  simp only [Adds, new_val, toBytes_nil, List.nil_append] at this
  rw [this]
  show uvar s.val.length ++ encAll s.val = uvar (utf8 t).length ++ utf8 t
  rw [encAll_u8, ← ht, toBytes_length]

/-- A hash of a domain and what was added to it. -/
theorem sha_ok (hO : Hashes O sha B) {t : String} {b : Bytes} {x y : alloc.vec.Vec Std.U8} {r : D32}
    (hx : toBytes x.val = enc t) (hy : Adds b x y) (h : O.sha256 y.deref = ok r) :
    hashIn t b ∈ B ∧ dg r = hashOf sha t b := by
  have := hO h
  rw [deref_val, hy, hx] at this
  exact this

theorem name_hash_ok (hO : Hashes O sha B) {n : ce.Name} {r : D32} (h : real.name_hash O n = ok r) :
    hashIn "ce1/name" (enc n) ∈ B ∧ dg r = nameHash sha n := by
  unfold real.name_hash at h; run at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact sha_ok hO (domain_ok hx "ce1/name") (name_adds hy) h

theorem decl_hash_ok (hO : Hashes O sha B) {d : ce.Decl} {r : D32} (h : real.decl_hash O d = ok r) :
    hashIn "ce1/decl" (enc d) ∈ B ∧ dg r = declHash sha d := by
  unfold real.decl_hash at h; run at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact sha_ok hO (domain_ok hx "ce1/decl") (decl_adds hy) h

theorem header_hash_ok (hO : Hashes O sha B) {d : ce.Decl} {r : D32} (h : real.header_hash O d = ok r) :
    hashIn "ce1/decl" (enc (header d)) ∈ B ∧ dg r = declHash sha (header d) := by
  unfold real.header_hash at h; run at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact sha_ok hO (domain_ok hx "ce1/decl") (header_adds hy) h

theorem axioms_hash_ok (hO : Hashes O sha B) {l : Slice ce.Name} {r : D32}
    (h : real.axioms_hash O l = ok r) :
    hashIn "ce1/axioms" (enc l.val) ∈ B ∧ dg r = axiomsHash sha l.val := by
  unfold real.axioms_hash at h; run at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact sha_ok hO (domain_ok hx "ce1/axioms") (names_adds hy) h

theorem names_hash_ok (hO : Hashes O sha B) {l : Slice ce.Name} {r : D32}
    (h : real.names_hash O l = ok r) :
    hashIn "ce1/names" (enc l.val) ∈ B ∧ dg r = namesHash sha l.val := by
  unfold real.names_hash at h; run at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact sha_ok hO (domain_ok hx "ce1/names") (names_adds hy) h

theorem journal_hash_ok (hO : Hashes O sha B) {j : Jr} {r : D32} (h : real.journal_hash O j = ok r) :
    hashIn "ce1/journal" (enc j) ∈ B ∧ dg r = hashOf sha "ce1/journal" (enc j) := by
  unfold real.journal_hash at h; run at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact sha_ok hO (domain_ok hx "ce1/journal") (journal_adds hy) h

theorem env_leaf_ok (hO : Hashes O sha B) {k h f a n r : D32} (hr : real.env_leaf O k h f a n = ok r) :
    let b := enc (dg k) ++ enc (dg h) ++ enc (dg f) ++ enc (dg a) ++ enc (dg n)
    hashIn "ce1/leaf/env-decl" b ∈ B ∧ dg r = hashOf sha "ce1/leaf/env-decl" b := by
  unfold real.env_leaf at hr; run at hr
  obtain ⟨x, hx, y1, h1, y2, h2, y3, h3, y4, h4, y5, h5, hr⟩ := hr
  exact sha_ok hO (domain_ok hx "ce1/leaf/env-decl") ((((digest_adds h1).trans (digest_adds h2)).trans
    (digest_adds h3)).trans (digest_adds h4) |>.trans (digest_adds h5)) hr

/-! ## The host -/

theorem usize_u32 {i : Usize} (h : (UScalar.cast .U64 i).val < 4294967296) :
    UInt32.ofNat (UScalar.cast .U32 (UScalar.cast .U64 i)).val = UInt32.ofNat i.val ∧ i.val < 2 ^ 32 := by
  have h1 : (UScalar.cast .U64 i).val = i.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt i)
  have h2 : (UScalar.cast .U32 (UScalar.cast .U64 i)).val = (UScalar.cast .U64 i).val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simpa using h)
  rw [h2, h1]; exact ⟨rfl, by omega⟩

/-- Compare two values by their encodings. -/
theorem enc_eq_ok {α : Type} [Codec α] {a b : α} {x y : alloc.vec.Vec Std.U8} {r : Bool}
    (hx : Adds (enc a) (.new _) x) (hy : Adds (enc b) (.new _) y)
    (h : ce.bytes_eq x.deref y.deref = ok r) : r = true ↔ a = b := by
  simp only [Adds, new_val, toBytes_nil, List.nil_append] at hx hy
  rw [vec_eq_ok h, ← enc_eq (a := a), ← hx, ← hy]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ vec_val_inj (toBytes_inj h)⟩

theorem real_basics (O : real.Outside S) {builtins : List (Decl (syn ce.Name ce.Expr ce.Decl))}
    (hb : ∀ d ∈ builtins, ∀ n ∈ d.names, n ∈ builtinNames) :
    Basics (realHost O) allowedAxioms builtins where
  name_eq := name_eq_ok
  key := key_ok
  names := names_ok
  refs := refs_ok
  is_entry := by
    intro d e h
    simp only [real.Real.Insts.Margin_coreHostHostNameDeclArrayU832KernelIdVecU8.is_entry] at h
    run at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    exact ((enc_eq_ok (entry_adds hx) (decl_adds hy) h).1 rfl).symm
  is_statement := is_statement_ok
  is_safe := fun h ↦ (is_safe_ok h).symm
  is_module_kind := is_module_kind_ok
  allowed_axioms := allowed_ok
  builtin_names := fun h d hd n hn ↦ builtin_ok h ▸ hb d hd n hn
  digest_eq := by
    intro a b r h
    simp only [real.Real.Insts.Margin_coreHostHostNameDeclArrayU832KernelIdVecU8.digest_eq] at h
    run at h
    rw [bytes_eq_ok h]
    simp only [Array.val_to_slice]
    exact ⟨array_val_inj, fun h ↦ h ▸ rfl⟩
  kernel_eq := by
    intro a b r h
    simp only [real.Real.Insts.Margin_coreHostHostNameDeclArrayU832KernelIdVecU8.kernel_eq] at h
    run at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    exact enc_eq_ok (kernel_adds hx) (kernel_adds hy) h
  module_eq := vec_eq_ok

/-- The order of `uses`: that of their encodings. -/
def useLt (a b : data.Use D32 Mod) : Prop := Before (enc a) (enc b)

theorem hashed {x : HashInput ce.Name ce.Decl D32} {r : D32}
    (h : hashIn (outer sha x).1 (outer sha x).2 ∈ B ∧ dg r = hashOf sha (outer sha x).1 (outer sha x).2)
    (hi : inner x ⊆ B := by exact Set.empty_subset _)
    (hs : ∀ s i, x = .leafSalt s i → i < 2 ^ 32 := by exact fun _ _ h ↦ nomatch h) :
    x ∈ usedIn sha B ∧ r = hashFn sha x := ⟨⟨h.1, hi, hs⟩, eq_ofDg h.2⟩

/-- Unfold a function of the real host, and split its steps. -/
local macro "host" n:ident "at" h:ident : tactic => `(tactic| (simp only [$n:ident] at $h:ident; run at $h:ident))

open real.Real.Insts.Margin_coreHostHostNameDeclArrayU832KernelIdVecU8 in
/-- **The real host hashes with `hashFn sha`**, which is the formats' hashes. -/
theorem real_computes (hO : Hashes O sha B) {builtins : List (Decl (syn ce.Name ce.Expr ce.Decl))}
    (hb : ∀ d ∈ builtins, ∀ n ∈ d.names, n ∈ builtinNames) :
    Computes (realHost O) allowedAxioms builtins (hashFn sha) (usedIn sha B) num useLt :=
  { real_basics O hb with
    digest_lt := fun {a b} h ↦ by
      host digest_lt at h
      have := bytes_lt_ok h
      simp only [Array.val_to_slice] at this
      exact number_mono (by simp) this
    use_lt := fun h ↦ by
      host use_lt at h
      obtain ⟨x, hx, y, hy, h⟩ := h
      have := bytes_lt_ok h
      have hx := use_adds hx
      have hy := use_adds hy
      simp only [Adds, new_val, toBytes_nil, List.nil_append] at hx hy
      rwa [deref_val, deref_val, hx, hy] at this
    hash_empty := fun h ↦ by
      host hash_empty at h
      obtain ⟨x, hx, h⟩ := h
      exact hashed (x := .empty) (sha_ok hO (domain_ok hx "ce1/empty") (adds_nil _) h)
    hash_node := fun {a b r} h ↦ by
      host hash_node at h
      obtain ⟨x, hx, y, hy, z, hz, h⟩ := h
      exact hashed (x := .node a b) (sha_ok hO (domain_ok hx "ce1/node") ((digest_adds hy).trans (digest_adds hz)) h)
    hash_name := fun {n r} h ↦ hashed (x := .nameOf n) (name_hash_ok hO h)
    hash_leaf_salt := fun {s i r} h ↦ by
      host hash_leaf_salt at h
      obtain ⟨_, ha, x, hx, y, hy, z, hz, h⟩ := h
      have hi : (UScalar.cast .U64 i).val < 4294967296 := by
        by_contra hn
        have : ¬ (UScalar.cast .U64 i) < 4294967296#u64 := by scalar_tac
        simp [massert, this] at ha
      have hu := usize_u32 hi
      have := sha_ok hO (domain_ok hx "ce1/leaf-salt") ((digest_adds hy).trans (u32_adds hz)) h
      rw [hu.1] at this
      exact hashed (x := .leafSalt s i.val) this (hs := fun _ _ h ↦ by cases h; exact hu.2)
    hash_private_leaf := fun {s d a r} h ↦ by
      host hash_private_leaf at h
      obtain ⟨x, hx, y1, h1, k, hk, n, hn, y2, h2, e, he, y3, h3, ax, ha, y4, h4, h⟩ := h
      rw [key_ok hk] at hn
      have hn : _ ∧ dg n = nameHash sha (key d) := name_hash_ok hO hn
      have he := decl_hash_ok hO he
      have ha := axioms_hash_ok hO ha
      have := sha_ok hO (domain_ok hx "ce1/leaf/private")
        (((digest_adds h1).trans (digest_adds h2)).trans (digest_adds h3) |>.trans (digest_adds h4)) h
      refine hashed (x := .privLeaf s d a.val) ?_ (by
        simp only [inner, Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨he.1, ha.1⟩)
      simp only [outer]
      rw [← hn.2, ← he.2, ← ha.2]; exact this
    hash_public_leaf := fun {d a r} h ↦ by
      host hash_public_leaf at h
      obtain ⟨x, hx, k, hk, n, hn, y2, h2, e, he, y3, h3, ax, ha, y4, h4, h⟩ := h
      rw [key_ok hk] at hn
      have hn : _ ∧ dg n = nameHash sha (key d) := name_hash_ok hO hn
      have he := decl_hash_ok hO he
      have ha := axioms_hash_ok hO ha
      have := sha_ok hO (domain_ok hx "ce1/leaf/public")
        ((digest_adds h2).trans (digest_adds h3) |>.trans (digest_adds h4)) h
      refine hashed (x := .pubLeaf d a.val) ?_ (by
        simp only [inner, Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨he.1, ha.1⟩)
      simp only [outer]
      rw [← hn.2, ← he.2, ← ha.2]; exact this
    hash_env_decl := fun {d a n r} h ↦ by
      host hash_env_decl at h
      obtain ⟨k, hk, nk, hnk, hd, hhd, f, hf, ax, ha, ns, hns, h⟩ := h
      rw [key_ok hk] at hnk
      have hnk : _ ∧ dg nk = nameHash sha (key d) := name_hash_ok hO hnk
      have hhd := header_hash_ok hO hhd
      have hf := decl_hash_ok hO hf
      have ha := axioms_hash_ok hO ha
      have hns := names_hash_ok hO hns
      have := env_leaf_ok hO h
      refine ⟨(hashed (x := .decl d) hf).1, hashed (x := .envDecl (DeclForm.header d) _ a.val n.val) ?_ (by
        simp only [inner, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨hhd.1, ha.1, hns.1⟩)⟩
      rw [← (hashed (x := .decl d) hf).2]
      simp only [outer, DeclForm.key_header]
      rw [← hnk.2, ← hhd.2, ← ha.2, ← hns.2]; exact this
    hash_env_statement := fun {hd x a n r} h ↦ by
      host hash_env_statement at h
      obtain ⟨k, hk, nk, hnk, hh, hhd, ax, ha, ns, hns, h⟩ := h
      rw [key_ok hk] at hnk
      have hnk : _ ∧ dg nk = nameHash sha (key hd) := name_hash_ok hO hnk
      have hhd := decl_hash_ok hO hhd
      have ha := axioms_hash_ok hO ha
      have hns := names_hash_ok hO hns
      have := env_leaf_ok hO h
      refine hashed (x := .envDecl hd x a.val n.val) ?_ (by
        simp only [inner, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨hhd.1, ha.1, hns.1⟩)
      simp only [outer]
      rw [← hnk.2, ← hhd.2, ← ha.2, ← hns.2]; exact this
    hash_env_name := fun {a b r} h ↦ by
      host hash_env_name at h
      obtain ⟨x, hx, y, hy, z, hz, h⟩ := h
      exact hashed (x := .envName a b)
        (sha_ok hO (domain_ok hx "ce1/leaf/env-name") ((digest_adds hy).trans (digest_adds hz)) h)
    hash_env_root := fun {a n b m r} h ↦ by
      host hash_env_root at h
      obtain ⟨x, hx, y1, h1, y2, h2, y3, h3, y4, h4, h⟩ := h
      exact hashed (x := .envRoot a n.val b m.val) (sha_ok hO (domain_ok hx "ce1/env-root")
        ((((digest_adds h1).trans (size_adds h2)).trans (digest_adds h3)).trans (size_adds h4)) h) }

open real.Real.Insts.Margin_coreHostHostNameDeclArrayU832KernelIdVecU8 in
theorem real_says (hO : Hashes O sha B) (hB : ¬ CollisionIn sha B)
    {W : Ideal ce.Name ce.Expr ce.Decl D32 KId Mod} {h : S} {w : Msg} (hs : OutsideSays O sha B W h w) :
    Says (realHost O) W ⟨h⟩ w where
  receipt := fun {j} hr ↦ by
    host receipt at hr
    obtain ⟨x, hx, hr⟩ := hr
    obtain ⟨j', hj, hm⟩ := hs.receipt hr
    have hx := journal_adds hx
    simp only [Adds, new_val, toBytes_nil, List.nil_append] at hx
    rw [deref_val, hx] at hj
    obtain rfl := Codec.inj hj
    exact hm
  approved := fun {o p j} ha ↦ by
    host approved at ha
    obtain ⟨m, hm, ha⟩ := ha
    obtain ⟨p', j', hj, hB', hmsg⟩ := hs.signed ha
    simp only [real.approval_message] at hm
    run at hm
    obtain ⟨x, hx, d, hd, hm⟩ := hm
    have hd := journal_hash_ok hO hd
    have hm : toBytes m.val = _ ++ _ := digest_adds hm
    have hx : toBytes x.val = enc (Purpose.domain (match p with | .Publish => .publish | .Cite => .cite)) := by
      cases p <;> run at hx
      · exact domain_ok hx "ce1/publish/v1"
      · exact domain_ok hx "ce1/cite/v1"
    rw [deref_val, hm, hx] at hj
    have hj : enc _ ++ enc (dg d) = enc _ ++ enc _ := hj
    obtain ⟨h1, h2⟩ := enc_append_eq.1 hj
    have h2 : dg d = _ := enc_eq.1 h2
    have := inner_eq hB hd.1 hB' (hd.2.symm.trans h2)
    subst this
    have hp : purposeOf p' = purpose p := by
      cases p <;> cases p' <;> first | rfl | exact absurd h1 (by dsimp only; decide)
    rwa [hp] at hmsg
  lists_signed := fun ha ↦ hs.lists_signed ha

/-- **The real host is correct** (A5), and says only what is there (A1, A2). `kernel` and
`module` are how layer 2 names the kernel IDs and the module IDs; `builtins`, the standard
declarations of nanoda's built-in names (A7). -/
theorem real_correct (hO : Hashes O sha B) (hB : ¬ CollisionIn sha B)
    {builtins : List (Decl (syn ce.Name ce.Expr ce.Decl))}
    (hb : ∀ d ∈ builtins, ∀ n ∈ d.names, n ∈ builtinNames)
    (kernel : KId → Kernel) {module : Mod → Module} (hm : Function.Injective module) :
    ∃ W : Ideal ce.Name ce.Expr ce.Decl D32 KId Mod, W.kernel = kernel ∧ W.module = module ∧
      W.Ax = allowedAxioms ∧ W.builtins = builtins ∧ Correct (realHost O) W ∧
      ∀ {h w}, OutsideSays O sha B W h w → Says (realHost O) W ⟨h⟩ w := by
  have : Countable UInt8 := (show Function.Injective UInt8.toNat from fun _ _ ↦ UInt8.toNat_inj.1).countable
  have : Countable Bytes := inferInstanceAs (Countable (List UInt8))
  have hN : Function.Injective (enc (α := ce.Name)) := fun _ _ ↦ Codec.inj
  have hT : Function.Injective (enc (α := ce.Decl)) := fun _ _ ↦ Codec.inj
  have : Countable ce.Name := hN.countable
  have : Countable ce.Decl := hT.countable
  obtain ⟨W, h1, h2, h3, h4, hC⟩ := correct_of_computes (real_computes hO hb) kernel hm num_inj
    (fun h h' ↦ lt_trans h h') (fun _ ↦ lt_irrefl _) (hashFn_inj hB)
  exact ⟨W, h1, h2, h3, h4, hC, real_says hO hB⟩

end MarginCore
