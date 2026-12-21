/-
# A real hash: correct on the inputs that do not collide

`Correct` compares the host's hashes with ideal, injective ones. No hash of 32 bytes is
injective, so no real host that hashes every input is `Correct`. What holds of a real
host is:

* its hash functions return `sha x`, for the input `x` they are given (`Computes`);
* `sha` has no collision among the inputs `used` that were hashed (A5).

`guard H used` is host `H`, but it fails on an input outside `used`. **`guard_correct`**:
then `guard H used` is `Correct`, for some ideal host. So `core` holds of the guest and the
verifier that run with `H`, in any execution whose hashed inputs are all in `used`, if
these inputs have no collision. (An execution is finite, so there is such a finite set.)
-/
module

public import MarginCore.Refinement

@[expose] public section

namespace MarginCore

open Aeneas Aeneas.Std Result
open margin_core
open MarginModel hiding Input Opening Source
open MarginModel.Formats (DeclForm)

/-- What the core hashes, by domain. -/
inductive HashInput (N T D : Type) where
  | empty
  | node (a b : D)
  | nameOf (n : N)
  | leafSalt (salt : D) (i : ℕ)
  | privLeaf (salt : D) (e : T) (ax : List N)
  | pubLeaf (e : T) (ax : List N)
  | decl (d : T)
  | envDecl (header : T) (full : D) (ax names : List N)
  | envName (n key : D)
  | envRoot (decls : D) (n : ℕ) (names : D) (m : ℕ)

variable {N E T S D K M : Type} [DeclForm N E T]

/-- **Host `H` hashes with `sha`**: each hash function, if it returns, returns `sha` of
its input. `num` reads a digest as a number, `module` and `kernel` name IDs, and `lt` is
the order of `uses`. -/
structure Computes (H : host.Host S N T D K M) (Ax : List N) (builtins : List (Decl (syn N E T)))
    (sha : HashInput N T D → D) (num : D → ℕ) (lt : data.Use D M → data.Use D M → Prop) : Prop
    extends Basics H Ax builtins where
  digest_lt : ∀ {a b}, H.digest_lt a b = ok true → num a < num b
  use_lt : ∀ {a b}, H.use_lt a b = ok true → lt a b
  hash_empty : ∀ {r}, H.hash_empty = ok r → r = sha .empty
  hash_node : ∀ {a b r}, H.hash_node a b = ok r → r = sha (.node a b)
  hash_name : ∀ {n r}, H.hash_name n = ok r → r = sha (.nameOf n)
  hash_leaf_salt : ∀ {s i r}, H.hash_leaf_salt s i = ok r → r = sha (.leafSalt s i.val)
  hash_private_leaf : ∀ {s d a r}, H.hash_private_leaf s d a = ok r → r = sha (.privLeaf s d a.val)
  hash_public_leaf : ∀ {d a r}, H.hash_public_leaf d a = ok r → r = sha (.pubLeaf d a.val)
  hash_env_decl : ∀ {d a n r}, H.hash_env_decl d a n = ok r →
    r = sha (.envDecl (DeclForm.header d) (sha (.decl d)) a.val n.val)
  hash_env_statement : ∀ {h x a n r}, H.hash_env_statement h x a n = ok r →
    r = sha (.envDecl h x a.val n.val)
  hash_env_name : ∀ {a b r}, H.hash_env_name a b = ok r → r = sha (.envName a b)
  hash_env_root : ∀ {a n b m r}, H.hash_env_root a n b m = ok r →
    r = sha (.envRoot a n.val b m.val)

open Classical in
/-- `r`, if `p`; else fail. -/
noncomputable def onlyIf {α : Type} (p : Prop) (r : Result α) : Result α := if p then r else fail .panic

theorem onlyIf_ok {α : Type} {p : Prop} {r : Result α} {a : α} : onlyIf p r = ok a ↔ p ∧ r = ok a := by
  unfold onlyIf; split <;> simp_all

/-- Host `H`, but it fails on a hash input outside `used`. -/
noncomputable def guard (H : host.Host S N T D K M) (sha : HashInput N T D → D)
    (used : Set (HashInput N T D)) : host.Host S N T D K M :=
  { H with
    hash_empty := onlyIf (.empty ∈ used) H.hash_empty
    hash_node a b := onlyIf (.node a b ∈ used) (H.hash_node a b)
    hash_name n := onlyIf (.nameOf n ∈ used) (H.hash_name n)
    hash_leaf_salt s i := onlyIf (.leafSalt s i.val ∈ used) (H.hash_leaf_salt s i)
    hash_private_leaf s d a := onlyIf (.privLeaf s d a.val ∈ used) (H.hash_private_leaf s d a)
    hash_public_leaf d a := onlyIf (.pubLeaf d a.val ∈ used) (H.hash_public_leaf d a)
    hash_env_decl d a n := onlyIf (.decl d ∈ used ∧
      .envDecl (DeclForm.header d) (sha (.decl d)) a.val n.val ∈ used) (H.hash_env_decl d a n)
    hash_env_statement h x a n := onlyIf (.envDecl h x a.val n.val ∈ used) (H.hash_env_statement h x a n)
    hash_env_name a b := onlyIf (.envName a b ∈ used) (H.hash_env_name a b)
    hash_env_root a n b m := onlyIf (.envRoot a n.val b m.val ∈ used) (H.hash_env_root a n b m) }

/-! ## The ideal host: `sha` on `used`, a numbering elsewhere -/

namespace Hashing

/-- An input over digests, as one over layer 2's hashes. -/
def lift (f : D → Hash) : HashInput N T D → HashInput N T Hash
  | .empty => .empty
  | .node a b => .node (f a) (f b)
  | .nameOf n => .nameOf n
  | .leafSalt s i => .leafSalt (f s) i
  | .privLeaf s e ax => .privLeaf (f s) e ax
  | .pubLeaf e ax => .pubLeaf e ax
  | .decl d => .decl d
  | .envDecl h x ax ns => .envDecl h (f x) ax ns
  | .envName a b => .envName (f a) (f b)
  | .envRoot a n b m => .envRoot (f a) n (f b) m

theorem lift_inj {f : D → Hash} (hf : Function.Injective f) :
    Function.Injective (lift (N := N) (T := T) f) := by
  intro x y h
  cases x <;> cases y <;> simp_all [lift, hf.eq_iff]

/-- Inputs, and all leaves of layer 2, can be numbered. -/
theorem exists_code [Countable N] [Countable T] :
    ∃ code : HashInput N T Hash ⊕ Leaf (syn N E T) → ℕ, Function.Injective code := by
  have : Countable Hash := Hash.id_injective.countable
  let f : HashInput N T Hash → ℕ × List Hash × List ℕ × List N × List N × List T
    | .empty => (0, [], [], [], [], [])
    | .node a b => (1, [a, b], [], [], [], [])
    | .nameOf n => (2, [], [], [n], [], [])
    | .leafSalt s i => (3, [s], [i], [], [], [])
    | .privLeaf s e ax => (4, [s], [], ax, [], [e])
    | .pubLeaf e ax => (5, [], [], ax, [], [e])
    | .decl d => (6, [], [], [], [], [d])
    | .envDecl h x ax ns => (7, [x], [], ax, ns, [h])
    | .envName a b => (8, [a, b], [], [], [], [])
    | .envRoot a n b m => (9, [a, b], [n, m], [], [], [])
  have hf : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp_all [f]
  have : Countable (HashInput N T Hash) := hf.countable
  let g : Entry (syn N E T) → N × List N × T × Option T × Bool × List N :=
    fun e ↦ (e.name, e.aux, e.stmt, e.body, e.isThm, e.axioms)
  have hg : Function.Injective g := by
    intro a b h
    simp only [g, Prod.mk.injEq] at h
    cases a; cases b; simp_all
  have : Countable (Entry (syn N E T)) := hg.countable
  let l : Leaf (syn N E T) → Option Hash × Entry (syn N E T)
    | .pub e => (none, e)
    | .priv s e => (some s, e)
  have hl : Function.Injective l := by
    intro a b h
    cases a <;> cases b <;> simp_all [l]
  have : Countable (Leaf (syn N E T)) := hl.countable
  exact exists_injective_nat _

/-- Entries are what they mean: `entryOf` tells entries apart. -/
theorem entryOf_inj {d d' : T} {a a' : List N} (hd : DeclForm.entry d = d)
    (hd' : DeclForm.entry d' = d') (h : (entryOf d a : Entry (syn N E T)) = entryOf d' a') :
    d = d' ∧ a = a' := by
  simp only [entryOf, meaning, declOf, Entry.mk.injEq] at h
  obtain ⟨-, -, hs, hb, hk, ha⟩ := h
  refine ⟨?_, ha⟩
  have key : ∀ d : T, DeclForm.entry d = d →
      (DeclForm.kind d == .thm || DeclForm.assumed d) = true → DeclForm.header d = d := by
    intro d hd h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · rwa [DeclForm.entry_thm, ite_eq_left (by simpa using h)] at hd
    · exact assumed_header d h
  by_cases h1 : (DeclForm.kind d == .thm || DeclForm.assumed d) = true <;>
    by_cases h2 : (DeclForm.kind d' == .thm || DeclForm.assumed d') = true
  · rw [← key d hd h1, ← key d' hd' h2]; exact hs
  · simp [h1, h2] at hb
  · simp [h1, h2] at hb
  · simpa [h1, h2] using hb

variable (sha : HashInput N T D → D) (num : D → ℕ) (used : Set (HashInput N T D))
  (code : HashInput N T Hash ⊕ Leaf (syn N E T) → ℕ)

/-- A digest is an even number. -/
def digest (d : D) : Hash := ⟨2 * num d⟩

open Classical in
/-- `sha`, on `used`; an odd number of its own for each other input. -/
noncomputable def ideal (y : HashInput N T Hash) : Hash :=
  if h : ∃ x ∈ used, lift (digest num) x = y then digest num (sha h.choose) else ⟨2 * code (.inl y) + 1⟩

variable {sha num used code}

theorem digest_inj (hn : Function.Injective num) : Function.Injective (digest num) := by
  intro a b h
  simp only [digest, Hash.mk.injEq] at h
  exact hn (by omega)

theorem ideal_used (hn : Function.Injective num) {x : HashInput N T D} (hx : x ∈ used) :
    ideal sha num used code (lift (digest num) x) = digest num (sha x) := by
  have h : ∃ x' ∈ used, lift (digest num) x' = lift (digest num) x := ⟨x, hx, rfl⟩
  rw [ideal, dite_eq_left h, lift_inj (digest_inj hn) h.choose_spec.2]

theorem ideal_inj (hn : Function.Injective num) (hs : Set.InjOn sha used)
    (hc : Function.Injective code) : Function.Injective (ideal sha num used code) := by
  intro y y' h
  unfold ideal at h
  split at h <;> split at h
  · next h1 h2 =>
    have := hs h1.choose_spec.1 h2.choose_spec.1 (digest_inj hn h)
    rw [← h1.choose_spec.2, ← h2.choose_spec.2, this]
  · simp only [digest, Hash.mk.injEq] at h; omega
  · simp only [digest, Hash.mk.injEq] at h; omega
  · simp only [Hash.mk.injEq] at h; exact Sum.inl_injective (hc (by omega))

open Classical in
/-- A leaf that a host can hash, as an input. -/
noncomputable def input : Leaf (syn N E T) → Option (HashInput N T Hash)
  | .pub e => if h : ∃ p : T × List N, DeclForm.entry p.1 = p.1 ∧ e = entryOf p.1 p.2 then
      some (.pubLeaf h.choose.1 h.choose.2) else none
  | .priv s e => if h : ∃ p : T × List N, DeclForm.entry p.1 = p.1 ∧ e = entryOf p.1 p.2 then
      some (.privLeaf s h.choose.1 h.choose.2) else none

theorem input_pub {d : T} (a : List N) (hd : DeclForm.entry d = d) :
    input (.pub (entryOf d a : Entry (syn N E T))) = some (.pubLeaf d a) := by
  have h : ∃ p : T × List N, DeclForm.entry p.1 = p.1 ∧
      (entryOf d a : Entry (syn N E T)) = entryOf p.1 p.2 := ⟨(d, a), hd, rfl⟩
  have := entryOf_inj hd h.choose_spec.1 h.choose_spec.2
  rw [input, dite_eq_left h, ← this.1, ← this.2]

theorem input_priv (s : Hash) {d : T} (a : List N) (hd : DeclForm.entry d = d) :
    input (.priv s (entryOf d a : Entry (syn N E T))) = some (.privLeaf s d a) := by
  have h : ∃ p : T × List N, DeclForm.entry p.1 = p.1 ∧
      (entryOf d a : Entry (syn N E T)) = entryOf p.1 p.2 := ⟨(d, a), hd, rfl⟩
  have := entryOf_inj hd h.choose_spec.1 h.choose_spec.2
  rw [input, dite_eq_left h, ← this.1, ← this.2]

/-- What a leaf's input says of it. -/
theorem input_eq {l : Leaf (syn N E T)} {x : HashInput N T Hash} (h : input l = some x) :
    (∃ d a, x = .pubLeaf d a ∧ l = .pub (entryOf d a)) ∨
      ∃ s d a, x = .privLeaf s d a ∧ l = .priv s (entryOf d a) := by
  cases l with
  | pub e =>
    simp only [input] at h
    split at h
    · next he => cases h; exact .inl ⟨_, _, rfl, congrArg _ he.choose_spec.2⟩
    · cases h
  | priv s e =>
    simp only [input] at h
    split at h
    · next he => cases h; exact .inr ⟨_, _, _, rfl, congrArg _ he.choose_spec.2⟩
    · cases h

variable (sha num used code) in
/-- The ideal hash of leaves: of their input; or, for a leaf no host can hash, a number of
its own. -/
noncomputable def leaf (l : Leaf (syn N E T)) : Hash :=
  match input l with
  | some x => ideal sha num used code x
  | none => ⟨2 * code (.inr l) + 1⟩

theorem ideal_ne (hc : Function.Injective code) (y : HashInput N T Hash) (l : Leaf (syn N E T)) :
    ideal sha num used code y ≠ ⟨2 * code (.inr l) + 1⟩ := by
  unfold ideal
  split
  · simp only [digest, ne_eq, Hash.mk.injEq]; omega
  · simp only [ne_eq, Hash.mk.injEq]
    exact fun h ↦ Sum.inl_ne_inr (hc (by omega : code (.inl y) = code (.inr l)))

theorem leaf_inj (hn : Function.Injective num) (hs : Set.InjOn sha used)
    (hc : Function.Injective code) : Function.Injective (leaf sha num used code) := by
  intro l l' h
  unfold leaf at h
  split at h <;> split at h
  · next x hx _ y hy =>
    have := ideal_inj hn hs hc h
    subst this
    rcases input_eq hx with ⟨d, a, rfl, rfl⟩ | ⟨s, d, a, rfl, rfl⟩ <;>
      rcases input_eq hy with ⟨d', a', he, rfl⟩ | ⟨s', d', a', he, rfl⟩ <;> cases he <;> rfl
  · exact absurd h (ideal_ne hc _ _)
  · exact absurd h.symm (ideal_ne hc _ _)
  · simp only [Hash.mk.injEq] at h
    exact Sum.inr_injective (hc (by omega))

/-- No leaf has the ideal hash of an input that is not a leaf. -/
theorem leaf_ne (hn : Function.Injective num) (hs : Set.InjOn sha used)
    (hc : Function.Injective code) (l : Leaf (syn N E T)) {y : HashInput N T Hash}
    (h1 : ∀ d a, y ≠ .pubLeaf d a) (h2 : ∀ s d a, y ≠ .privLeaf s d a) :
    leaf sha num used code l ≠ ideal sha num used code y := by
  unfold leaf
  split
  · next x hx =>
    intro h
    have := ideal_inj hn hs hc h
    subst this
    rcases input_eq hx with ⟨d, a, he, -⟩ | ⟨s, d, a, he, -⟩
    · exact h1 d a he
    · exact h2 s d a he
  · exact fun h ↦ ideal_ne hc _ _ h.symm

end Hashing

open Hashing in
/-- **A real host is correct on inputs without collisions.** If `H` hashes with `sha`, and
`sha` has no collision among the inputs `used`, then `H`, kept to these inputs, is correct
for some ideal host with the same axioms and built-in names. -/
theorem guard_correct [Countable N] [Countable T] {H : host.Host S N T D K M} {Ax : List N}
    {builtins : List (Decl (syn N E T))} {sha : HashInput N T D → D} {num : D → ℕ}
    {lt : data.Use D M → data.Use D M → Prop} (C : Computes H Ax builtins sha num lt)
    (kernel : K → Kernel) {module : M → Module} (hm : Function.Injective module)
    (hn : Function.Injective num) (lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ a, ¬ lt a a) {used : Set (HashInput N T D)} (hs : Set.InjOn sha used) :
    ∃ W : Ideal N E T D K M, W.kernel = kernel ∧ W.module = module ∧ W.Ax = Ax ∧
      W.builtins = builtins ∧ Correct (guard H sha used) W := by
  obtain ⟨code, hc⟩ := exists_code (N := N) (E := E) (T := T)
  have hi := ideal_inj (code := code) hn hs hc
  have hu := fun x hx ↦ ideal_used (sha := sha) (used := used) (code := code) hn (x := x) hx
  let I := ideal sha num used code
  let use (u : data.Use D M) : Hash × Module × Principal :=
    (digest num u.iface, module u.module, ⟨(digest num u.owner).id⟩)
  have use_inj : Function.Injective use := by
    intro u v h
    simp only [use, Prod.mk.injEq, Abstract.Principal.mk.injEq] at h
    have h1 := digest_inj hn h.1
    have h2 := hm h.2.1
    have h3 := digest_inj hn (Hash.id_injective h.2.2)
    cases u; cases v; simp_all
  let W : Ideal N E T D K M :=
    { digest := digest num
      kernel := kernel
      module := module
      digest_inj := digest_inj hn
      module_inj := hm
      Ax := Ax
      builtins := builtins
      tree :=
        { leaf := leaf sha num used code
          node := fun a b ↦ I (.node a b)
          empty := I .empty
          leaf_inj := leaf_inj hn hs hc
          node_inj := fun h ↦ by simpa using hi h
          leaf_ne_node := fun l a b ↦ leaf_ne hn hs hc l (by simp) (by simp)
          empty_ne_node := fun a b h ↦ by simpa using hi h
          empty_ne_leaf := fun l h ↦ leaf_ne hn hs hc l (by simp) (by simp) h.symm }
      leafSalt := fun s i ↦ I (.leafSalt s i)
      nameHash := fun n ↦ I (.nameOf n)
      declHash := fun d ↦ I (.decl d)
      envDecl := fun h x a n ↦ I (.envDecl h x a n)
      envName := fun a b ↦ I (.envName a b)
      envRoot := fun a n b m ↦ I (.envRoot a n b m)
      decl_inj := fun _ _ h ↦ by simpa using hi h
      envDecl_inj := fun h ↦ by simpa using hi h
      envName_inj := fun h ↦ by simpa using hi h
      envRoot_inj := fun h ↦ by simpa using hi h
      useLt := fun a b ↦ ∃ u v, a = use u ∧ b = use v ∧ lt u v
      useLt_trans := by
        rintro _ _ _ ⟨u, v, rfl, rfl, h⟩ ⟨v', w, hv, rfl, h'⟩
        cases use_inj hv
        exact ⟨u, w, rfl, rfl, lt_trans h h'⟩
      useLt_irrefl := by
        rintro _ ⟨u, v, rfl, hv, h⟩
        cases use_inj hv
        exact lt_irrefl _ h }
  have basics : Basics (guard H sha used) W.Ax W.builtins := { C.toBasics with }
  refine ⟨W, rfl, rfl, rfl, rfl, ⟨basics, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b h
    have := C.digest_lt h
    show 2 * num a < 2 * num b
    omega
  · intro r h
    obtain ⟨hx, h⟩ := onlyIf_ok.1 h
    rw [C.hash_empty h]; exact (hu _ hx).symm
  · intro a b r h
    obtain ⟨hx, h⟩ := onlyIf_ok.1 h
    rw [C.hash_node h]; exact (hu _ hx).symm
  · intro n r h
    obtain ⟨hx, h⟩ := onlyIf_ok.1 h
    rw [C.hash_name h]; exact (hu _ hx).symm
  · intro s i r h
    obtain ⟨hx, h⟩ := onlyIf_ok.1 h
    rw [C.hash_leaf_salt h]; exact (hu _ hx).symm
  · intro s d a r h hd
    obtain ⟨hx, h⟩ := onlyIf_ok.1 h
    rw [C.hash_private_leaf h]
    show digest num _ = leaf sha num used code _
    rw [leaf, input_priv _ _ hd]; exact (hu _ hx).symm
  · intro d a r h hd
    obtain ⟨hx, h⟩ := onlyIf_ok.1 h
    rw [C.hash_public_leaf h]
    show digest num _ = leaf sha num used code _
    rw [leaf, input_pub _ hd]; exact (hu _ hx).symm
  · intro d a n r h
    obtain ⟨⟨hd, hx⟩, h⟩ := onlyIf_ok.1 h
    rw [C.hash_env_decl h]
    show _ = I (.envDecl _ (I (.decl d)) _ _)
    rw [show I (.decl d) = digest num (sha (.decl d)) from hu _ hd]
    exact (hu _ hx).symm
  · intro h x a n r he
    obtain ⟨hx, he⟩ := onlyIf_ok.1 he
    rw [C.hash_env_statement he]; exact (hu _ hx).symm
  · intro a b r h
    obtain ⟨hx, h⟩ := onlyIf_ok.1 h
    rw [C.hash_env_name h]; exact (hu _ hx).symm
  · intro a n b m r h
    obtain ⟨hx, h⟩ := onlyIf_ok.1 h
    rw [C.hash_env_root h]; exact (hu _ hx).symm
  · intro a b h
    exact ⟨a, b, rfl, rfl, C.use_lt h⟩

end MarginCore
