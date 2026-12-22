/-
# Formats, draft: terms as tables

A term written as a tree writes a subterm used twice twice. Here a term is a **table**: each
distinct subterm once, as a node whose children are indices of earlier nodes; the last node
is the term itself (the root). `CE.lean` writes the terms of declarations so.

A term has many tables; exactly one is `Valid`:

* children come earlier;
* nodes strictly increase, by height, then by bytes (`KeyLt`);
* every node but the root is some node's child.

A reader refuses every other table. `check` does this with one step per node and child,
comparing each node only with the one before.

A node's bytes hold its children's indices, which depend on the order. This is not
circular: children have smaller height, so when the nodes of one height are sorted, their
children's indices are already fixed. (Bytes alone would not do: a parent could have to
come before its child.)

What is proved: `table t` is valid and stands for `t` (`table_valid`, `expand_table`); a
valid table is the table of the term it stands for (`table_expand`), so tables that stand
for the same term are equal (`valid_unique`); a term's bytes read back in one way only
(the last `Codec` instance).

The names a term mentions can be read off the nodes of its table (`Table.mem_refs`).

Names of bound variables and binder kinds are left out: kernels ignore them, and Lean's
exporter does not keep them reliably. The types of names (`N`), universe levels (`L`) and
literals (`V`) are parameters: those of `CE.lean`, or those of `margin-core`.
-/
module

public import MarginModel.Concrete.Formats.Codec
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Induction
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Lex

@[expose] public section

namespace MarginModel.Formats.Draft

/-! ## Nodes and terms -/

/-- One node of a term, with children in `α`: terms in a term, indices in a table. -/
inductive Node (N L V α : Type) where
  | bvar : ℕ → Node N L V α
  | sort : L → Node N L V α
  | const : N → List L → Node N L V α
  | app : α → α → Node N L V α
  | lam : α → α → Node N L V α
  | forallE : α → α → Node N L V α
  | letE : α → α → α → (nondep : Bool) → Node N L V α
  | lit : V → Node N L V α
  | proj : N → ℕ → α → Node N L V α
  deriving DecidableEq, Repr

/-- A term. -/
inductive Term (N L V : Type) where
  | mk : Node N L V (Term N L V) → Term N L V
  deriving Repr

variable {N L V : Type}

namespace Node

variable {α β γ : Type}

def children : Node N L V α → List α
  | .bvar _ | .sort _ | .const _ _ | .lit _ => []
  | .app a b | .lam a b | .forallE a b => [a, b]
  | .letE a b c _ => [a, b, c]
  | .proj _ _ a => [a]

def map (f : α → β) : Node N L V α → Node N L V β
  | .bvar i => .bvar i
  | .sort l => .sort l
  | .const n us => .const n us
  | .app a b => .app (f a) (f b)
  | .lam a b => .lam (f a) (f b)
  | .forallE a b => .forallE (f a) (f b)
  | .letE a b c nd => .letE (f a) (f b) (f c) nd
  | .lit l => .lit l
  | .proj s i a => .proj s i (f a)

/-- The height of a node, from its children's: 0 without children, otherwise one more than
the highest child. -/
def height (n : Node N L V ℕ) : ℕ := (n.children.map (· + 1)).foldr max 0

theorem children_map (f : α → β) (n : Node N L V α) : (n.map f).children = n.children.map f := by
  cases n <;> rfl

theorem map_map (f : α → β) (g : β → γ) (n : Node N L V α) :
    (n.map f).map g = n.map (g ∘ f) := by cases n <;> rfl

theorem map_congr {f g : α → β} {n : Node N L V α} (h : ∀ c ∈ n.children, f c = g c) :
    n.map f = n.map g := by cases n <;> simp_all [children, map]

theorem map_id (n : Node N L V α) : n.map id = n := by cases n <;> rfl

theorem map_inj {f g : α → β} {n m : Node N L V α} (h : n.map f = m.map g)
    (hc : ∀ c ∈ n.children, ∀ d ∈ m.children, f c = g d → c = d) : n = m := by
  cases n <;> cases m <;> simp_all [children, map]

/-- A tag, then the fields in order. -/
def enc [Codec N] [Codec L] [Codec V] [Codec α] : Node N L V α → Bytes
  | .bvar i => 0 :: Codec.enc i
  | .sort l => 1 :: Codec.enc l
  | .const n us => 2 :: (Codec.enc n ++ Codec.enc us)
  | .app a b => 3 :: (Codec.enc a ++ Codec.enc b)
  | .lam a b => 4 :: (Codec.enc a ++ Codec.enc b)
  | .forallE a b => 5 :: (Codec.enc a ++ Codec.enc b)
  | .letE a b c nd => 6 :: (Codec.enc a ++ Codec.enc b ++ Codec.enc c ++ Codec.enc nd)
  | .lit l => 7 :: Codec.enc l
  | .proj s i a => 8 :: (Codec.enc s ++ Codec.enc i ++ Codec.enc a)

instance [Codec N] [Codec L] [Codec V] [Codec α] : Codec (Node N L V α) where
  enc := Node.enc
  unamb {a a' r r'} h := by
    cases a <;> cases a' <;> simp only [Node.enc] at h <;> peel <;> simp_all

theorem lt_height {n : Node N L V ℕ} {c : ℕ} (h : c ∈ n.children) : c < n.height := by
  cases n <;> simp_all [children, height] <;> omega

end Node

namespace Term

def node : Term N L V → Node N L V (Term N L V) | ⟨n⟩ => n

theorem mk_node (t : Term N L V) : ⟨t.node⟩ = t := by cases t; rfl

/-- The height of the tree: 0 for a leaf. -/
def height : Term N L V → ℕ
  | ⟨.bvar _⟩ | ⟨.sort _⟩ | ⟨.const _ _⟩ | ⟨.lit _⟩ => 0
  | ⟨.app a b⟩ | ⟨.lam a b⟩ | ⟨.forallE a b⟩ => max a.height b.height + 1
  | ⟨.letE a b c _⟩ => max a.height (max b.height c.height) + 1
  | ⟨.proj _ _ a⟩ => a.height + 1

/-- The term and everything below it, with repetitions. -/
def subterms : Term N L V → List (Term N L V)
  | t@⟨.bvar _⟩ | t@⟨.sort _⟩ | t@⟨.const _ _⟩ | t@⟨.lit _⟩ => [t]
  | t@⟨.app a b⟩ | t@⟨.lam a b⟩ | t@⟨.forallE a b⟩ => t :: (a.subterms ++ b.subterms)
  | t@⟨.letE a b c _⟩ => t :: (a.subterms ++ b.subterms ++ c.subterms)
  | t@⟨.proj _ _ a⟩ => t :: a.subterms

/-- Equality, as a program (Lean does not derive it for a type nested like `Term`). -/
def same [DecidableEq N] [DecidableEq L] [DecidableEq V] : Term N L V → Term N L V → Bool
  | ⟨.bvar i⟩, ⟨.bvar i'⟩ => i = i'
  | ⟨.sort l⟩, ⟨.sort l'⟩ => l = l'
  | ⟨.const n us⟩, ⟨.const n' us'⟩ => n = n' ∧ us = us'
  | ⟨.app a b⟩, ⟨.app a' b'⟩ | ⟨.lam a b⟩, ⟨.lam a' b'⟩
  | ⟨.forallE a b⟩, ⟨.forallE a' b'⟩ => a.same a' && b.same b'
  | ⟨.letE a b c nd⟩, ⟨.letE a' b' c' nd'⟩ =>
    a.same a' && b.same b' && c.same c' && nd == nd'
  | ⟨.lit l⟩, ⟨.lit l'⟩ => l = l'
  | ⟨.proj s i a⟩, ⟨.proj s' i' a'⟩ => decide (s = s' ∧ i = i') && a.same a'
  | _, _ => false

theorem same_iff [DecidableEq N] [DecidableEq L] [DecidableEq V] : ∀ {s t : Term N L V}, s.same t = true ↔ s = t
  | ⟨n⟩, ⟨m⟩ => by cases n <;> cases m <;> simp [same, same_iff, and_assoc]

instance [DecidableEq N] [DecidableEq L] [DecidableEq V] : DecidableEq (Term N L V) := fun _ _ ↦ decidable_of_iff _ same_iff

theorem height_eq (t : Term N L V) : t.height = (t.node.map height).height := by
  obtain ⟨n⟩ := t
  cases n <;> simp [height, node, Node.map, Node.height, Node.children]

theorem mem_subterms {s t : Term N L V} :
    s ∈ t.subterms ↔ s = t ∨ ∃ c ∈ t.node.children, s ∈ c.subterms := by
  obtain ⟨n⟩ := t
  cases n <;> simp [subterms, node, Node.children]

theorem height_child {c t : Term N L V} (h : c ∈ t.node.children) : c.height < t.height := by
  rw [height_eq t]
  exact Node.lt_height (by rw [Node.children_map]; exact List.mem_map_of_mem h)

theorem subterms_trans {r s t : Term N L V} (h : r ∈ s.subterms) (h' : s ∈ t.subterms) :
    r ∈ t.subterms := by
  obtain ⟨k, hk⟩ : ∃ k, k = t.height := ⟨_, rfl⟩
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
  rcases mem_subterms.1 h' with rfl | ⟨c, hc, h'⟩
  · exact h
  · exact mem_subterms.2 (.inr ⟨c, hc, ih _ (hk ▸ height_child hc) h' rfl⟩)

theorem height_subterm {s t : Term N L V} (h : s ∈ t.subterms) : s.height ≤ t.height := by
  obtain ⟨k, hk⟩ : ∃ k, k = t.height := ⟨_, rfl⟩
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
  rcases mem_subterms.1 h with rfl | ⟨c, hc, h⟩
  · exact le_rfl
  · have := height_child hc
    exact (ih _ (hk ▸ this) h rfl).trans this.le

/-- A subterm other than the term itself is a child of a subterm. -/
theorem parent {s t : Term N L V} (h : s ∈ t.subterms) (hne : s ≠ t) :
    ∃ p ∈ t.subterms, s ∈ p.node.children := by
  obtain ⟨k, hk⟩ : ∃ k, k = t.height := ⟨_, rfl⟩
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
  obtain ⟨c, hc, h⟩ := (mem_subterms.1 h).resolve_left hne
  by_cases e : s = c
  · exact ⟨t, mem_subterms.2 (.inl rfl), e ▸ hc⟩
  · obtain ⟨p, hp, hs⟩ := ih _ (hk ▸ height_child hc) h e rfl
    exact ⟨p, mem_subterms.2 (.inr ⟨c, hc, hp⟩), hs⟩

end Term

/-! ## The names a term mentions

`lit v` is the type of literal `v`, which a term mentions too. -/

/-- The names in a node: a constant, the structure of a projection, the type of a literal. -/
def Node.refs {α : Type} (lit : V → N) : Node N L V α → List N
  | .const n _ | .proj n _ _ => [n]
  | .lit v => [lit v]
  | _ => []

/-- The names a term mentions. -/
def Term.refs (lit : V → N) : Term N L V → List N
  | ⟨.bvar _⟩ | ⟨.sort _⟩ => []
  | ⟨.const n _⟩ => [n]
  | ⟨.app a b⟩ | ⟨.lam a b⟩ | ⟨.forallE a b⟩ => a.refs lit ++ b.refs lit
  | ⟨.letE a b c _⟩ => a.refs lit ++ b.refs lit ++ c.refs lit
  | ⟨.lit v⟩ => [lit v]
  | ⟨.proj s _ a⟩ => s :: a.refs lit

theorem Term.mem_refs {lit : V → N} {n : N} (t : Term N L V) :
    n ∈ t.refs lit ↔ ∃ s ∈ t.subterms, n ∈ s.node.refs lit := by
  obtain ⟨k, hk⟩ : ∃ k, k = t.height := ⟨_, rfl⟩
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
  have ih : ∀ c ∈ t.node.children, _ := fun c hc ↦ ih _ (hk ▸ height_child hc) c rfl
  obtain ⟨m⟩ := t
  cases m <;> simp_all [refs, subterms, node, Node.refs, Node.children, or_and_right, exists_or]

/-! ## Tables -/

abbrev Table (N L V : Type) := List (Node N L V ℕ)

/-- Compute a value for each node, first to last, from the values of its children. (`d`
stands for a child that does not come earlier; valid tables have none.) -/
def scan {α : Type} (f : Node N L V α → α) (d : α) (T : Table N L V) : Array α :=
  T.foldl (fun xs n ↦ xs.push (f (n.map (xs.getD · d)))) #[]

/-- What an index that is out of range stands for. -/
def noTerm : Term N L V := ⟨.bvar 0⟩

/-- The term of each node. -/
def Table.terms (T : Table N L V) : Array (Term N L V) := scan .mk noTerm T

/-- **The term a table stands for**: the last node's. -/
def Table.expand (T : Table N L V) : Term N L V := T.terms.getD (T.length - 1) noTerm

/-- What nodes are ordered by: height, then bytes. -/
def Table.keys [Codec N] [Codec L] [Codec V] (T : Table N L V) : List (ℕ × Bytes) :=
  (scan Node.height 0 T).toList.zip (T.map enc)

def KeyLt (a b : ℕ × Bytes) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ BytesLt a.2 b.2

/-- `BytesLt`, as a program. -/
def bytesLt : Bytes → Bytes → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: x, b :: y => a < b || (a == b && bytesLt x y)

theorem bytesLt_iff : ∀ {x y : Bytes}, bytesLt x y = true ↔ BytesLt x y
  | [], [] | _ :: _, [] | [], _ :: _ => by simp [bytesLt, BytesLt]
  | a :: x, b :: y => by
    simp [bytesLt, BytesLt, bytesLt_iff (x := x) (y := y), List.cons_lt_cons_iff]

instance : DecidableRel BytesLt := fun _ _ ↦ decidable_of_iff _ bytesLt_iff

instance : DecidableRel KeyLt := fun a b ↦
  inferInstanceAs (Decidable (a.1 < b.1 ∨ a.1 = b.1 ∧ BytesLt a.2 b.2))

/-- The one table of a term that readers accept. -/
structure Table.Valid [Codec N] [Codec L] [Codec V] (T : Table N L V) : Prop where
  nonempty : T ≠ []
  /-- Children come earlier. -/
  earlier : ∀ p ∈ T.zipIdx, ∀ c ∈ p.1.children, c < p.2
  /-- Each node is greater than the one before. -/
  sorted : T.keys.IsChain KeyLt
  /-- Every node but the last is a child. -/
  used : ∀ i < T.length - 1, i ∈ T.flatMap Node.children

/-- Which of the indices below `n` occur in `l`. -/
def marks (n : ℕ) (l : List ℕ) : Array Bool :=
  l.foldl (fun m c ↦ m.setIfInBounds c true) (.replicate n false)

/-- The check a reader runs. -/
def Table.check [Codec N] [Codec L] [Codec V] (T : Table N L V) : Bool :=
  !T.isEmpty && T.zipIdx.all (fun p ↦ p.1.children.all (· < p.2)) &&
    decide (T.keys.IsChain KeyLt) && (marks (T.length - 1) (T.flatMap Node.children)).toList.all id

section

variable [DecidableEq N] [DecidableEq L] [DecidableEq V]

/-- The node of `t`, its children numbered by their place in `ts`. -/
def number (ts : List (Term N L V)) (t : Term N L V) : Node N L V ℕ := t.node.map (ts.idxOf ·)

/-- The terms of `S` of height below `h`, in table order: those of each height are sorted
by their bytes, which need only the places of the terms before. -/
def order [Codec N] [Codec L] [Codec V] (S : List (Term N L V)) : ℕ → List (Term N L V)
  | 0 => []
  | h + 1 =>
    let ts := order S h
    ts ++ (S.filter (·.height = h)).insertionSort
      fun a b ↦ ¬ BytesLt (enc (number ts b)) (enc (number ts a))

/-- **The table of a term.** -/
def table [Codec N] [Codec L] [Codec V] (t : Term N L V) : Table N L V :=
  let ts := order t.subterms.dedup (t.height + 1)
  ts.map (number ts)

end

/-! ## What `scan` computes -/

section scan

variable {α : Type} (f : Node N L V α → α) (d : α)

theorem getD_push (xs : Array α) (a : α) (i : ℕ) :
    (xs.push a).getD i d = if i = xs.size then a else xs.getD i d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.getD_eq_getD_getElem?]
  split <;> rfl

theorem scan_snoc (T : Table N L V) (n : Node N L V ℕ) :
    scan f d (T ++ [n]) = (scan f d T).push (f (n.map ((scan f d T).getD · d))) := by
  simp [scan]

theorem scan_size (T : Table N L V) : (scan f d T).size = T.length := by
  induction T using List.reverseRecOn with
  | nil => rfl
  | append_singleton T n ih => simp [scan_snoc, ih]

/-- Every child comes earlier. -/
def Table.Closed (T : Table N L V) : Prop :=
  ∀ i, ∀ h : i < T.length, ∀ c ∈ T[i].children, c < i

theorem scan_get {T : Table N L V} (hT : T.Closed) {i : ℕ} (hi : i < T.length) :
    (scan f d T).getD i d = f (T[i].map ((scan f d T).getD · d)) := by
  induction T using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton T n ih =>
    have hT' : Table.Closed T := fun j hj c hc ↦
      hT j (by simp; omega) c (by rwa [List.getElem_append_left hj])
    have push : ∀ c < T.length, (scan f d (T ++ [n])).getD c d = (scan f d T).getD c d := by
      intro c hc
      rw [scan_snoc, getD_push, scan_size, ite_eq_right hc.ne]
    have hc := hT i hi
    by_cases h : i < T.length
    · rw [push i h, ih hT' h]
      simp only [List.getElem_append_left h] at hc ⊢
      rw [Node.map_congr fun c hm ↦ push c ((hc c hm).trans h)]
    · obtain rfl : i = T.length := by simp at hi; omega
      simp only [List.getElem_concat_length] at hc ⊢
      rw [Node.map_congr fun c hm ↦ push c (hc c hm), scan_snoc, getD_push, scan_size,
        ite_eq_left rfl]

end scan

namespace Table

/-- The term of node `i`. -/
def term (T : Table N L V) (i : ℕ) : Term N L V := T.terms.getD i noTerm

theorem term_eq {T : Table N L V} (hT : T.Closed) {i : ℕ} (hi : i < T.length) :
    T.term i = ⟨T[i].map T.term⟩ := scan_get Term.mk noTerm hT hi

/-- The heights computed from the nodes are the heights of the terms. -/
theorem heights_eq (T : Table N L V) (i : ℕ) :
    (scan Node.height 0 T).getD i 0 = (T.term i).height := by
  unfold term terms
  induction T using List.reverseRecOn generalizing i with
  | nil => simp [scan, noTerm, Term.height]
  | append_singleton T n ih =>
    rw [scan_snoc, scan_snoc, getD_push, getD_push, scan_size, scan_size]
    split
    · rw [Term.height_eq, Term.node, Node.map_map]
      exact congrArg _ (Node.map_congr fun c _ ↦ ih c)
    · exact ih i

variable [Codec N] [Codec L] [Codec V]

theorem keys_length (T : Table N L V) : T.keys.length = T.length := by simp [keys, scan_size]

theorem keys_get {T : Table N L V} {i : ℕ} (hi : i < T.length) :
    T.keys[i]'(by rwa [keys_length]) = ((T.term i).height, enc T[i]) := by
  simp [keys, ← heights_eq, Array.getD_eq_getD_getElem?, scan_size, hi]

end Table

theorem KeyLt.trans {a b c : ℕ × Bytes} (h : KeyLt a b) (h' : KeyLt b c) : KeyLt a c := by
  rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h1', h2'⟩
  · exact .inl (h.trans h')
  · exact .inl (h1' ▸ h)
  · exact .inl (h1 ▸ h')
  · exact .inr ⟨h1.trans h1', List.lt_trans (α := UInt8) h2 h2'⟩

theorem KeyLt.irrefl (a : ℕ × Bytes) : ¬ KeyLt a a := by
  rintro (h | ⟨-, h⟩)
  · exact lt_irrefl _ h
  · exact List.lt_irrefl (α := UInt8) _ h

theorem KeyLt.total (a b : ℕ × Bytes) : KeyLt a b ∨ a = b ∨ KeyLt b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact .inl (.inl h)
  · by_cases h1 : a.2 < b.2
    · exact .inl (.inr ⟨h, h1⟩)
    · by_cases h2 : b.2 < a.2
      · exact .inr (.inr (.inr ⟨h.symm, h2⟩))
      · exact .inr (.inl (Prod.ext h (List.le_antisymm h2 h1)))
  · exact .inr (.inr (.inl h))

instance : Trans KeyLt KeyLt KeyLt := ⟨KeyLt.trans⟩

variable [Codec N] [Codec L] [Codec V]

/-! ## Two valid tables of one term are equal -/

namespace Table.Valid

variable {T T' : Table N L V}

theorem closed (h : T.Valid) : T.Closed := fun i hi c hc ↦
  h.earlier (T[i], i) (List.mk_mem_zipIdx_iff_getElem?.2 (by simp [hi])) c hc

theorem length_pos (h : T.Valid) : 0 < T.length := List.length_pos_iff.2 h.nonempty

/-- The key of node `i`. -/
theorem lt (h : T.Valid) {i j : ℕ} (hij : i < j) (hj : j < T.length) :
    KeyLt ((T.term i).height, enc T[i]) ((T.term j).height, enc T[j]) := by
  have := List.pairwise_iff_getElem.1 (List.isChain_iff_pairwise.1 h.sorted) i j
    (by rw [keys_length]; omega) (by rwa [keys_length]) hij
  rwa [keys_get, keys_get] at this

/-- Different nodes stand for different terms. -/
theorem term_inj (h : T.Valid) (i : ℕ) : ∀ {j : ℕ}, i < T.length → j < T.length →
    T.term i = T.term j → i = j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro j hi hj e
  have e' := e
  rw [term_eq h.closed hi, term_eq h.closed hj, Term.mk.injEq] at e'
  have hn : T[i] = T[j] := Node.map_inj e' fun c hc d hd ↦
    have := h.closed i hi c hc
    ih c this (this.trans hi) ((h.closed j hj d hd).trans hj)
  rcases lt_trichotomy i j with l | l | l
  · exact absurd (h.lt l hj) (by rw [e, hn]; exact KeyLt.irrefl _)
  · exact l
  · exact absurd (h.lt l hi) (by rw [e, hn]; exact KeyLt.irrefl _)

/-- The terms of a table are the subterms of its root. -/
theorem terms_eq (h : T.Valid) (s : Term N L V) :
    (∃ i < T.length, T.term i = s) ↔ s ∈ T.expand.subterms := by
  have pos := h.length_pos
  constructor
  · -- every node is below the root, from the last to the first
    rintro ⟨i, hi, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = T.length - 1 - i := ⟨_, rfl⟩
    induction k using Nat.strongRecOn generalizing i with
    | ind k ih =>
    by_cases hl : i = T.length - 1
    · subst hl; exact Term.mem_subterms.2 (.inl rfl)
    · obtain ⟨n, hn, hc⟩ := List.mem_flatMap.1 (h.used i (by omega))
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      have := h.closed j hj i hc
      refine Term.subterms_trans ?_ (ih _ (by omega) j hj rfl)
      refine Term.mem_subterms.2 (.inr ⟨T.term i, ?_, Term.mem_subterms.2 (.inl rfl)⟩)
      rw [term_eq h.closed hj]
      simpa [Term.node, Node.children_map] using ⟨i, hc, rfl⟩
  · suffices ∀ i < T.length, s ∈ (T.term i).subterms → ∃ i < T.length, T.term i = s from
      this (T.length - 1) (by omega)
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
    intro hi hs
    rcases Term.mem_subterms.1 hs with rfl | ⟨c, hc, hs⟩
    · exact ⟨i, hi, rfl⟩
    · rw [term_eq h.closed hi] at hc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (Node.children_map _ _ ▸ hc)
      have := h.closed i hi j hj
      exact ih j this (this.trans hi) hs

/-- If two tables agree before node `i` and `T'` has every term of `T`, then node `i` of `T`
is not before node `i` of `T'`: it would have no place in `T'`. -/
theorem not_lt (h : T.Valid) (h' : T'.Valid)
    (sub : ∀ i < T.length, ∃ j < T'.length, T'.term j = T.term i)
    {i : ℕ} (hi : i < T.length) (hi' : i < T'.length) (same : ∀ j < i, T.term j = T'.term j) :
    ¬ KeyLt ((T.term i).height, enc T[i]) ((T'.term i).height, enc T'[i]) := by
  intro lt
  obtain ⟨j, hj, e⟩ := sub i hi
  rcases Nat.lt_or_ge j i with l | l
  · exact l.ne (h.term_inj j (l.trans hi) hi ((same j l).trans e))
  · have e' := e
    rw [term_eq h'.closed hj, term_eq h.closed hi, Term.mk.injEq] at e'
    have hn : T[i] = T'[j] := Node.map_inj e'.symm fun c hc d hd hcd ↦
      have hci := h.closed i hi c hc
      h'.term_inj c (hci.trans hi') ((h'.closed j hj d hd).trans hj) (same c hci ▸ hcd)
    rw [← e, hn] at lt
    rcases l.eq_or_lt with rfl | l
    · exact KeyLt.irrefl _ lt
    · exact KeyLt.irrefl _ (lt.trans (h'.lt l hj))

end Table.Valid

/-- **Canonical**: two valid tables that stand for the same term are equal. Where they first
differed, the smaller of the two nodes would be missing from the other table. -/
theorem valid_unique {T T' : Table N L V} (h : T.Valid) (h' : T'.Valid)
    (e : T.expand = T'.expand) : T = T' := by
  have sub : ∀ i < T.length, ∃ j < T'.length, T'.term j = T.term i := fun i hi ↦
    (h'.terms_eq _).2 (e ▸ (h.terms_eq _).1 ⟨i, hi, rfl⟩)
  have sub' : ∀ i < T'.length, ∃ j < T.length, T.term j = T'.term i := fun i hi ↦
    (h.terms_eq _).2 (e ▸ (h'.terms_eq _).1 ⟨i, hi, rfl⟩)
  have same : ∀ i, ∀ hi : i < T.length, ∀ hi' : i < T'.length,
      T[i] = T'[i] ∧ T.term i = T'.term i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
    intro hi hi'
    have ih : ∀ j < i, T.term j = T'.term j := fun j hj ↦
      (ih j hj (hj.trans hi) (hj.trans hi')).2
    have hn : T[i] = T'[i] := by
      rcases KeyLt.total ((T.term i).height, enc T[i]) ((T'.term i).height, enc T'[i])
        with l | l | l
      · exact absurd l (h.not_lt h' sub hi hi' ih)
      · exact Codec.inj (Prod.ext_iff.1 l).2
      · exact absurd l (h'.not_lt h sub' hi' hi fun j hj ↦ (ih j hj).symm)
    refine ⟨hn, ?_⟩
    rw [Table.term_eq h.closed hi, Table.term_eq h'.closed hi', ← hn,
      Node.map_congr fun c hc ↦ ih c (h.closed i hi c hc)]
  have len : T.length = T'.length := by
    rcases lt_trichotomy T.length T'.length with l | l | l
    · obtain ⟨j, hj, ej⟩ := sub' _ l
      exact absurd (h'.term_inj j (hj.trans l) l ((same j hj (hj.trans l)).2 ▸ ej)) hj.ne
    · exact l
    · obtain ⟨j, hj, ej⟩ := sub _ l
      exact absurd (h.term_inj j (hj.trans l) l ((same j (hj.trans l) hj).2 ▸ ej)) hj.ne
  exact List.ext_getElem len fun i hi hi' ↦ (same i hi hi').1

/-! ## The check is right -/

theorem marks_all {n : ℕ} {l : List ℕ} : (marks n l).toList.all id = true ↔ ∀ i < n, i ∈ l := by
  have key : ∀ (l : List ℕ) (m : Array Bool),
      (l.foldl (fun m c ↦ m.setIfInBounds c true) m).size = m.size ∧
      ∀ i : ℕ, (l.foldl (fun m c ↦ m.setIfInBounds c true) m)[i]? = some true ↔
        i < m.size ∧ (m[i]? = some true ∨ i ∈ l) := by
    intro l
    induction l with
    | nil => intro m; simp +contextual [Array.getElem?_eq_some_iff]
    | cons c l ih =>
      intro m
      obtain ⟨h1, h2⟩ := ih (m.setIfInBounds c true)
      refine ⟨by simpa using h1, fun i ↦ ?_⟩
      rw [List.foldl_cons, h2, Array.getElem?_setIfInBounds]
      by_cases hc : c = i
      · subst hc; simp +contextual
      · simp [hc, Ne.symm hc]
  obtain ⟨h1, h2⟩ := key l (.replicate n false)
  rw [Array.all_toList, Array.all_eq_true]
  constructor
  · intro h i hi
    have := (h2 i).1 (Array.getElem?_eq_some_iff.2 ⟨by simpa [h1] using hi, h i _⟩)
    simpa [Array.getElem?_replicate, hi] using this
  · intro h i hi
    have hi' : i < n := by simpa [marks, h1] using hi
    exact (Array.getElem?_eq_some_iff.1 ((h2 i).2 ⟨by simpa using hi', .inr (h i hi')⟩)).2

theorem check_iff {T : Table N L V} : T.check = true ↔ T.Valid := by
  simp only [Table.check, Bool.and_eq_true, marks_all]
  simp only [decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ ↦ ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ ↦ ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

instance (T : Table N L V) : Decidable T.Valid := decidable_of_iff _ check_iff

/-! ## The names of a table -/

/-- **The names of a valid table's nodes are those its term mentions**: nobody needs to
write the term out. -/
theorem Table.mem_refs {T : Table N L V} (h : T.Valid) {lit : V → N} {n : N} :
    n ∈ T.flatMap (Node.refs lit) ↔ n ∈ T.expand.refs lit := by
  have node : ∀ i, ∀ hi : i < T.length, (T.term i).node.refs lit = T[i].refs lit := by
    intro i hi
    rw [term_eq h.closed hi]
    cases T[i] <;> rfl
  rw [Term.mem_refs, List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, hn⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact ⟨_, (h.terms_eq _).1 ⟨i, hi, rfl⟩, by rwa [node i hi]⟩
  · rintro ⟨s, hs, hn⟩
    obtain ⟨i, hi, rfl⟩ := (h.terms_eq s).2 hs
    exact ⟨_, List.getElem_mem hi, by rwa [← node i hi]⟩

/-! ## The table of a term is valid, and stands for it -/

variable [DecidableEq N] [DecidableEq L] [DecidableEq V]

/-- What `order` gives, for a set of terms `S` with all their children. -/
structure Ordered (S : List (Term N L V)) (h : ℕ) (ts : List (Term N L V)) : Prop where
  mem : ∀ t, t ∈ ts ↔ t ∈ S ∧ t.height < h
  sorted : ts.Pairwise fun a b ↦
    KeyLt (a.height, enc (number ts a)) (b.height, enc (number ts b))

omit [Codec N] [Codec L] [Codec V] in
/-- Adding terms at the end does not renumber children already there. -/
theorem number_append {ts us : List (Term N L V)} {t : Term N L V} (h : ∀ c ∈ t.node.children, c ∈ ts) :
    number (ts ++ us) t = number ts t :=
  Node.map_congr fun c hc ↦ List.idxOf_append_of_mem (h c hc)

omit [Codec N] [Codec L] [Codec V] in
theorem number_inj {ts : List (Term N L V)} {s t : Term N L V} (h : ∀ c ∈ s.node.children, c ∈ ts)
    (e : number ts s = number ts t) : s = t := by
  obtain ⟨n⟩ := s; obtain ⟨m⟩ := t
  exact congrArg _ (Node.map_inj e fun c hc d _ ↦ (List.idxOf_inj (h c hc)).1)

theorem order_ordered {S : List (Term N L V)} (nodup : S.Nodup)
    (closed : ∀ t ∈ S, ∀ c ∈ t.node.children, c ∈ S) : ∀ h, Ordered S h (order S h)
  | 0 => ⟨by simp [order], by simp [order]⟩
  | h + 1 => by
    have ih := order_ordered nodup closed h
    have child : ∀ t ∈ S, t.height ≤ h → ∀ c ∈ t.node.children, c ∈ order S h :=
      fun t ht hh c hc ↦ (ih.mem c).2 ⟨closed t ht c hc, (Term.height_child hc).trans_le hh⟩
    let le : Term N L V → Term N L V → Prop :=
      fun a b ↦ ¬ BytesLt (enc (number (order S h) b)) (enc (number (order S h) a))
    have : Std.Total le := ⟨fun _ _ ↦ List.le_total (α := UInt8) _ _⟩
    have : IsTrans (Term N L V) le := ⟨fun _ _ _ ↦ List.le_trans (α := UInt8)⟩
    have new : ∀ t, t ∈ (S.filter (·.height = h)).insertionSort le ↔ t ∈ S ∧ t.height = h := by
      simp
    refine ⟨fun t ↦ ?_, ?_⟩
    · show t ∈ order S h ++ (S.filter (·.height = h)).insertionSort le ↔ _
      rw [List.mem_append, ih.mem, new, ← and_or_left, Nat.lt_succ_iff_lt_or_eq]
    · show (order S h ++ (S.filter (·.height = h)).insertionSort le).Pairwise fun a b ↦
        KeyLt (_, enc (number (order S h ++ (S.filter (·.height = h)).insertionSort le) a))
          (_, enc (number (order S h ++ (S.filter (·.height = h)).insertionSort le) b))
      refine List.pairwise_append.2 ⟨ih.sorted.imp_of_mem fun {a b} ha hb lt ↦ ?_, ?_, ?_⟩
      · have ha := (ih.mem a).1 ha
        have hb := (ih.mem b).1 hb
        rwa [number_append (child a ha.1 ha.2.le), number_append (child b hb.1 hb.2.le)]
      · have nd : ((S.filter (·.height = h)).insertionSort le).Nodup :=
          (List.perm_insertionSort le _).nodup_iff.2 (nodup.filter _)
        refine ((List.pairwise_insertionSort le _).and nd).imp_of_mem
          fun {a b} ha hb ⟨hle, hne⟩ ↦ ?_
        have ha := (new a).1 ha
        have hb := (new b).1 hb
        have ca := child a ha.1 ha.2.le
        rw [number_append ca, number_append (child b hb.1 hb.2.le)]
        rcases KeyLt.total (a.height, enc (number (order S h) a))
          (b.height, enc (number (order S h) b)) with l | l | l
        · exact l
        · exact absurd (number_inj ca (Codec.inj (Prod.ext_iff.1 l).2)) hne
        · rcases l with l | ⟨-, l⟩
          · simp only [ha.2, hb.2, lt_irrefl] at l
          · exact absurd l hle
      · intro a ha b hb
        exact .inl (((ih.mem a).1 ha).2.trans_eq ((new b).1 hb).2.symm)

/-- `table t` is valid and its last node stands for `t`. -/
theorem table_spec (t : Term N L V) : (table t).Valid ∧ (table t).expand = t := by
  have closed : ∀ s ∈ t.subterms.dedup, ∀ c ∈ s.node.children, c ∈ t.subterms.dedup := by
    simp only [List.mem_dedup]
    exact fun s hs c hc ↦ Term.subterms_trans
      (Term.mem_subterms.2 (.inr ⟨c, hc, Term.mem_subterms.2 (.inl rfl)⟩)) hs
  obtain ⟨ts, hts⟩ : ∃ ts, ts = order t.subterms.dedup (t.height + 1) := ⟨_, rfl⟩
  have ord : Ordered _ _ ts := hts ▸ order_ordered (List.nodup_dedup _) closed _
  have hT : table t = ts.map (number ts) := by rw [hts]; rfl
  have mem : ∀ s, s ∈ ts ↔ s ∈ t.subterms := fun s ↦ by
    rw [ord.mem, List.mem_dedup, Nat.lt_succ_iff]
    exact ⟨And.left, fun h ↦ ⟨h, Term.height_subterm h⟩⟩
  have lt := List.pairwise_iff_getElem.1 ord.sorted
  -- a lower term comes earlier
  have lower : ∀ i j, ∀ hi : i < ts.length, ∀ hj : j < ts.length,
      ts[i].height < ts[j].height → i < j := by
    intro i j hi hj h
    rcases lt_trichotomy i j with l | rfl | l
    · exact l
    · exact absurd h (lt_irrefl _)
    · rcases lt j i hj hi l with l | l <;> simp only at l <;> omega
  -- where the children of a term are
  have child : ∀ i, ∀ hi : i < ts.length, ∀ c ∈ ts[i].node.children,
      ∃ h : ts.idxOf c < ts.length, ts[ts.idxOf c] = c ∧ ts.idxOf c < i := by
    intro i hi c hc
    have h : ts.idxOf c < ts.length := List.idxOf_lt_length_iff.2 <| (mem c).2 <|
      List.mem_dedup.1 (closed _ (List.mem_dedup.2 ((mem _).1 (List.getElem_mem hi))) c hc)
    have e := List.getElem_idxOf h
    exact ⟨h, e, lower _ _ h hi (e.symm ▸ Term.height_child hc)⟩
  have hc : (table t).Closed := by
    intro i hi c hc
    simp only [hT, List.length_map] at hi
    simp only [hT, List.getElem_map, number, Node.children_map, List.mem_map] at hc
    obtain ⟨c, hc, rfl⟩ := hc
    exact (child i hi c hc).2.2
  have len : (table t).length = ts.length := by rw [hT, List.length_map]
  have term : ∀ i, ∀ hi : i < ts.length, (table t).term i = ts[i] := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
    intro hi
    have node : (table t)[i]'(len ▸ hi) = number ts ts[i] := by simp only [hT, List.getElem_map]
    rw [Table.term_eq hc (len ▸ hi), node, number, Node.map_map, Node.map_congr (g := id),
      Node.map_id, Term.mk_node]
    · intro c hc
      obtain ⟨h, e, l⟩ := child i hi c hc
      exact (ih _ l h).trans e
  obtain ⟨r, hr, er⟩ := List.getElem_of_mem ((mem t).2 (Term.mem_subterms.2 (.inl rfl)))
  -- the root is last: a term after it would be at least as high, hence the root again
  have last : r = ts.length - 1 := by
    by_contra hne
    have l := lt r (ts.length - 1) hr (by omega) (by omega)
    have h := (mem _).1 (List.getElem_mem (l := ts) (n := ts.length - 1) (by omega))
    rcases Term.mem_subterms.1 h with h | ⟨c, hc, h⟩
    · rw [er, h] at l; exact KeyLt.irrefl _ l
    · have := (Term.height_subterm h).trans_lt (Term.height_child hc)
      rw [er] at l
      rcases l with l | l <;> simp only at l <;> omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact List.length_pos_iff.1 (by omega)
  · rintro ⟨n, i⟩ hp c hcn
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hp)
    exact hc i hi c hcn
  · refine List.isChain_iff_pairwise.2 (List.pairwise_iff_getElem.2 fun i j hi hj l ↦ ?_)
    rw [Table.keys_length] at hi hj
    rw [Table.keys_get hi, Table.keys_get hj, term i (len ▸ hi), term j (len ▸ hj)]
    simpa only [hT, List.getElem_map] using lt i j (len ▸ hi) (len ▸ hj) l
  · intro i hi
    have hi' : i < ts.length := by omega
    have ne : ts[i] ≠ t := fun e ↦ by
      have l := lt i r hi' hr (by omega)
      rw [e, er] at l; exact KeyLt.irrefl _ l
    obtain ⟨p, hp, hcp⟩ := Term.parent ((mem _).1 (List.getElem_mem hi')) ne
    have nd : ts.Nodup := ord.sorted.imp fun {a b} l e ↦ by subst e; exact KeyLt.irrefl _ l
    refine List.mem_flatMap.2 ⟨number ts p, hT ▸ List.mem_map_of_mem ((mem p).2 hp), ?_⟩
    rw [number, Node.children_map]
    exact List.mem_map.2 ⟨_, hcp, nd.idxOf_getElem i hi'⟩
  · show (table t).term _ = t
    rw [len, ← last, term r hr, er]

theorem table_valid (t : Term N L V) : (table t).Valid := (table_spec t).1

theorem expand_table (t : Term N L V) : (table t).expand = t := (table_spec t).2

theorem table_expand {T : Table N L V} (h : T.Valid) : table T.expand = T :=
  valid_unique (table_valid _) h (expand_table _)

/-- `table t` is the only table that passes the check and stands for `t`. -/
theorem table_eq_iff {t : Term N L V} {T : Table N L V} : table t = T ↔ T.check = true ∧ T.expand = t := by
  rw [check_iff]
  constructor
  · rintro rfl; exact table_spec t
  · rintro ⟨h, rfl⟩; exact table_expand h

/-- **Valid tables and terms correspond one to one.** -/
def tableEquiv : Term N L V ≃ { T : Table N L V // T.Valid } where
  toFun t := ⟨table t, table_valid t⟩
  invFun T := T.1.expand
  left_inv := expand_table
  right_inv T := Subtype.ext (table_expand T.2)

/-! ## Bytes -/

/-- A term is written as its table: the number of nodes, then the nodes. Its bytes read back
in one way only. -/
instance : Codec (Term N L V) where
  enc t := enc (table t)
  unamb {t t' r r'} h := by
    obtain ⟨h, hr⟩ := Codec.unamb h
    exact ⟨by rw [← expand_table t, h, expand_table], hr⟩

/-- What a reader does: a table followed by anything is the bytes of a term exactly when it
passes the check, and then of the term it stands for. -/
theorem enc_term_iff {T : Table N L V} {t : Term N L V} {r r' : Bytes} :
    enc T ++ r = enc t ++ r' ↔ T.check = true ∧ T.expand = t ∧ r = r' := by
  show enc T ++ r = enc (table t) ++ r' ↔ _
  rw [enc_append_eq, eq_comm (a := T), table_eq_iff, and_assoc]

/-! ## Examples -/

namespace Example

def f : Term String ℕ ℕ := ⟨.const "f" []⟩
def x : Term String ℕ ℕ := ⟨.bvar 0⟩
def fx : Term String ℕ ℕ := ⟨.app f x⟩

/-- `f x`: three nodes, the leaves in the order of their bytes. -/
example : table fx = [.bvar 0, .const "f" [], .app 1 0] :=
  table_eq_iff.2 (by decide +kernel)

/-- Sharing: in `(f x) (f x)`, `f x` is written once. -/
theorem shared : table (⟨.app fx fx⟩ : Term String ℕ ℕ) =
    [.bvar 0, .const "f" [], .app 1 0, .app 2 2] :=
  table_eq_iff.2 (by decide +kernel)

example : enc (⟨.app fx fx⟩ : Term String ℕ ℕ) =
    [4, 0, 0, 2, 1, 0x66, 0, 3, 1, 0, 3, 2, 2] := by
  show enc (table (⟨.app fx fx⟩ : Term String ℕ ℕ)) = _
  rw [shared]; decide +kernel

/-- Refused: leaves out of order, a node written twice, a node not used. -/
example : Table.check (N := String) (L := ℕ) (V := ℕ) [.const "f" [], .bvar 0, .app 0 1] = false ∧
    Table.check (N := String) (L := ℕ) (V := ℕ) [.bvar 0, .bvar 0, .app 0 1] = false ∧
    Table.check (N := String) (L := ℕ) (V := ℕ) [.bvar 0, .bvar 1, .app 0 0] = false := by decide +kernel

end Example

end MarginModel.Formats.Draft
