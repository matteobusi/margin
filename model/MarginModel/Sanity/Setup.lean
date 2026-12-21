/-
# Sanity checks: the setting

A hash satisfying A2, a semantics satisfying A8, and toy parameters. Statements are
evaluated: a kernel accepts any axiom, any declaration that is not safe, a declaration that holds, or anything if its
context states something false, or anything proved with axiom `0` (`sorryAx`); the axiom
policy refuses axiom `0`. Such a kernel is sound (A7, which assumes no module axioms:
K4), and resolves names (A6).

* Image `7` is Margin's guest; image `9` is the attacker's.
* Environment `5` is correct: `100` is `Real.pi := 3`, `101` is `Real.sin := Real.pi + 1`;
  `103` is `unsafe def bad : 0 = 1 := bad`, which A4 allows (it vouches only for safe
  declarations).
  Environment `6` is not: it has a theorem `102` of `False`.
* Margin's list key `2` signs the lists `L0`: image `7` with kernel `0`, environment `5`.
* Nobody is compromised.
-/
module

public import MarginModel.Spec.Properties
public import MarginModel.Concrete.Algorithms.Merkle
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace MarginModel.Sanity

open MarginModel StrandsLean

/-! ## A toy syntax -/

/-- A term: a number, a name, or a sum. -/
inductive Term where
  | num : ℕ → Term
  | const : ℕ → Term
  | add : Term → Term → Term
  deriving DecidableEq, Repr

/-- A statement: `ℕ` (the type of a definition) or an equation (what a theorem states). -/
inductive Stmt where
  | nat : Stmt
  | eq : Term → Term → Stmt
  deriving DecidableEq, Repr

/-- The names a term mentions. -/
def Term.consts : Term → List ℕ
  | .num _ => []
  | .const n => [n]
  | .add a b => a.consts ++ b.consts

/-- The names a statement mentions. -/
def Stmt.consts : Stmt → List ℕ
  | .nat => []
  | .eq a b => a.consts ++ b.consts

/-- The toy syntax. -/
abbrev Toy : Syntax where
  Name := ℕ
  Stmt := Stmt
  Term := Term
  stmtConsts := Stmt.consts
  consts := Term.consts

/-! The model's types, for the toy syntax. -/
abbrev Decl := MarginModel.Decl Toy
abbrev Entry := MarginModel.Entry Toy
abbrev Leaf := MarginModel.Leaf Toy
abbrev Tree := MarginModel.Tree Toy
abbrev HashFn := MarginModel.HashFn Toy
abbrev Params := MarginModel.Params Toy
abbrev Semantics := MarginModel.Semantics Toy

/-! ## A2 can hold -/

/-- Injective encodings of terms, statements and entries. -/
def encTerm : Term → ℕ
  | .num k => 3 * k
  | .const n => 3 * n + 1
  | .add a b => 3 * Nat.pair (encTerm a) (encTerm b) + 2

theorem encTerm_inj : Function.Injective encTerm := by
  intro a b h
  induction a generalizing b with
  | num k => cases b <;> simp only [encTerm] at h <;> first | omega | (congr 1; omega)
  | const n => cases b <;> simp only [encTerm] at h <;> first | omega | (congr 1; omega)
  | add a1 a2 ih1 ih2 =>
    cases b with
    | num _ | const _ => simp only [encTerm] at h; omega
    | add b1 b2 =>
      simp only [encTerm] at h
      have := Nat.pair_eq_pair.mp
        (by omega : Nat.pair (encTerm a1) (encTerm a2) = Nat.pair (encTerm b1) (encTerm b2))
      rw [ih1 this.1, ih2 this.2]

def encStmt : Stmt → ℕ
  | .nat => 0
  | .eq a b => Nat.pair (encTerm a) (encTerm b) + 1

theorem encStmt_inj : Function.Injective encStmt := by
  intro a b h
  cases a with
  | nat => cases b with
    | nat => rfl
    | eq _ _ => simp only [encStmt] at h; omega
  | eq a1 a2 => cases b with
    | nat => simp only [encStmt] at h; omega
    | eq b1 b2 =>
      simp only [encStmt] at h
      have := Nat.pair_eq_pair.mp
        (by omega : Nat.pair (encTerm a1) (encTerm a2) = Nat.pair (encTerm b1) (encTerm b2))
      rw [encTerm_inj this.1, encTerm_inj this.2]

def encEntry (e : Entry) : ℕ :=
  Encodable.encode (e.name, e.aux, encStmt e.stmt, e.body.map encTerm, e.isThm, e.axioms)

theorem encEntry_inj : Function.Injective encEntry := by
  intro a b h
  have := Encodable.encode_injective (α := ℕ × List ℕ × ℕ × Option ℕ × Bool × List ℕ) h
  simp only [Prod.mk.injEq] at this
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := this
  have h4' := Option.map_injective encTerm_inj h4
  cases a; cases b
  simp_all [encStmt_inj.eq_iff]

/-- Leaves, nodes and the empty tree in disjoint residues modulo 5. -/
def encLeaf : Leaf → ℕ
  | .pub e => 5 * encEntry e
  | .priv s e => 5 * Nat.pair s.id (encEntry e) + 1

theorem encLeaf_mod (l : Leaf) : encLeaf l % 5 < 3 := by
  cases l <;> simp [encLeaf]

def hash : HashFn where
  leaf l := ⟨encLeaf l⟩
  node a b := ⟨5 * Nat.pair a.id b.id + 3⟩
  empty := ⟨4⟩
  leaf_inj a b h := by
    simp only [Hash.mk.injEq] at h
    cases a <;> cases b <;> simp only [encLeaf] at h <;> try omega
    · exact congrArg _ (encEntry_inj (by omega))
    · rename_i s e s' e'
      have := Nat.pair_eq_pair.mp (by omega : Nat.pair s.id (encEntry e) = Nat.pair s'.id (encEntry e'))
      cases s; cases s'
      simp only at this
      rw [this.1, encEntry_inj this.2]
  node_inj {a b c d} h := by
    simp only [Hash.mk.injEq] at h
    have := Nat.pair_eq_pair.mp (by omega : Nat.pair a.id b.id = Nat.pair c.id d.id)
    cases a; cases b; cases c; cases d
    simp_all
  leaf_ne_node l _ _ := by have := encLeaf_mod l; simp only [ne_eq, Hash.mk.injEq]; omega
  empty_ne_node _ _ := by simp only [ne_eq, Hash.mk.injEq]; omega
  empty_ne_leaf l := by have := encLeaf_mod l; simp only [ne_eq, Hash.mk.injEq]; omega

theorem A2_satisfiable : Nonempty (Commitment Toy) := ⟨merkle hash⟩

/-! ## A semantics: evaluated statements

Statements mean what evaluation makes of them. This semantics is local (`toy_local`),
so A8 can hold. -/

/-- When names mean `M`, term `t` has value `v`. A number is its own value; a name has the
value of the body of what it means (a theorem, or a definition opened as a statement, has
none); a sum adds. -/
inductive Value (M : ℕ → Option Entry) : Term → ℕ → Prop
  | num (k : ℕ) : Value M (.num k) k
  | const (n : ℕ) (e : Entry) (b : Term) (v : ℕ) :
      M n = some e → e.body = some b → Value M b v → Value M (.const n) v
  | add (a b : Term) (x y : ℕ) : Value M a x → Value M b y → Value M (.add a b) (x + y)

/-- Entry `e` holds when names mean `M`: a definition's statement `ℕ` always does; an
equation does when both sides have the same value. -/
def toyHolds (M : ℕ → Option Entry) (e : Entry) : Prop :=
  match e.stmt with
  | .nat => True
  | .eq a b => ∃ v, Value M a v ∧ Value M b v

def toySem : Semantics := ⟨toyHolds⟩

theorem value_congr {M M' : ℕ → Option Entry} {x : Entry}
    (hwf : ∀ n e, M n = some e → ∀ b, e.body = some b → b.consts ⊆ e.refs) (hag : ∀ n, DependsOn M x n → M n = M' n) :
    ∀ {t v}, Value M t v → (∀ n ∈ t.consts, DependsOn M x n) → Value M' t v := by
  intro t v hv
  induction hv with
  | num k => exact fun _ ↦ .num k
  | const n e b v hM hb _ ih =>
    intro ht
    have hn : DependsOn M x n := ht n (by simp [Term.consts])
    refine .const n e b v (by rw [← hag n hn]; exact hM) hb (ih fun m hm ↦ ?_)
    exact .step n m e hn hM (hwf n e hM b hb hm)
  | add a b x' y _ _ iha ihb =>
    intro ht
    exact .add a b x' y (iha fun n hn ↦ ht n (by simp [Term.consts, hn]))
      (ihb fun n hn ↦ ht n (by simp [Term.consts, hn]))

/-- An entry mentions every name of its statement and of its body. -/
theorem entry_wf (e : Entry) :
    e.stmt.consts ⊆ e.refs ∧ ∀ b, e.body = some b → b.consts ⊆ e.refs := by
  refine ⟨fun n hn ↦ by simp [Entry.refs, hn], fun b hb n hn ↦ ?_⟩
  simp [Entry.refs, hb, hn]

/-- **A8 holds for evaluated statements.** -/
theorem toy_local : toySem.Local := by
  intro M M' x hag h
  have hx := entry_wf x
  have hwf : ∀ n e, M n = some e → e.stmt.consts ⊆ e.refs ∧
      ∀ b, e.body = some b → b.consts ⊆ e.refs := fun _ e _ ↦ entry_wf e
  change toyHolds M x at h; change toyHolds M' x
  rcases hs : x.stmt with _ | ⟨a, b⟩
  · simp [toyHolds, hs]
  · simp only [toyHolds, hs] at h ⊢
    obtain ⟨v, ha, hb⟩ := h
    have href : ∀ n ∈ (Stmt.eq a b).consts, DependsOn M x n :=
      fun n hn ↦ .ref n (hx.1 (by rw [hs]; exact hn))
    exact ⟨v, value_congr (fun n e h ↦ (hwf n e h).2) hag ha (fun n hn ↦ href n (by simp [Stmt.consts, hn])),
      value_congr (fun n e h ↦ (hwf n e h).2) hag hb (fun n hn ↦ href n (by simp [Stmt.consts, hn]))⟩

/-! ## Evaluating statements -/

/-- `False`. -/
def falseStmt : Stmt := .eq (.num 0) (.num 1)

/-- The value of `t` when names mean `M`, in at most `fuel` steps. -/
def eval (M : ℕ → Option Entry) : ℕ → Term → Option ℕ
  | 0, _ => none
  | _ + 1, .num k => some k
  | f + 1, .const n => ((M n).bind (·.body)).bind (eval M f)
  | f + 1, .add a b => (eval M f a).bind fun x ↦ (eval M f b).map (x + ·)

theorem eval_sound {M : ℕ → Option Entry} :
    ∀ (f : ℕ) (t : Term) (v : ℕ), eval M f t = some v → Value M t v
  | 0, _, _, h => by simp [eval] at h
  | f + 1, .num k, v, h => by simp only [eval, Option.some.injEq] at h; subst h; exact .num k
  | f + 1, .const n, v, h => by
    simp only [eval, Option.bind_eq_some_iff] at h
    obtain ⟨b, ⟨e, he, hb⟩, hv⟩ := h
    exact .const n e b v he hb (eval_sound f b v hv)
  | f + 1, .add a b, v, h => by
    simp only [eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact .add a b x y (eval_sound f a x hx) (eval_sound f b y hy)

theorem value_det {M : ℕ → Option Entry} {t : Term} {v : ℕ} (h : Value M t v) :
    ∀ {v'}, Value M t v' → v = v' := by
  induction h with
  | num k => intro v' h'; cases h'; rfl
  | const n e b v he hb _ ih =>
    intro v' h'
    cases h' with
    | const _ e' b' _ he' hb' hv' =>
      rw [he] at he'; cases he'; rw [hb] at hb'; cases hb'; exact ih hv'
  | add a b x y _ _ iha ihb =>
    intro v' h'
    cases h' with
    | add _ _ x' y' ha hb => rw [iha ha, ihb hb]

/-- `e` holds when names mean `M`, by evaluation. -/
def holdsB (M : ℕ → Option Entry) (e : Entry) : Bool :=
  match e.stmt with
  | .nat => true
  | .eq a b => match eval M 50 a, eval M 50 b with
    | some x, some y => x == y
    | _, _ => false

/-- `e` is false when names mean `M`, by evaluation. -/
def falseB (M : ℕ → Option Entry) (e : Entry) : Bool :=
  match e.stmt with
  | .nat => false
  | .eq a b => match eval M 50 a, eval M 50 b with
    | some x, some y => x != y
    | _, _ => false

theorem holdsB_sound {M : ℕ → Option Entry} {e : Entry} (h : holdsB M e = true) :
    toyHolds M e := by
  unfold holdsB at h; unfold toyHolds
  split at h
  · trivial
  · rename_i a b hs
    split at h
    · rename_i x y hx hy
      simp only [beq_iff_eq] at h; subst h
      exact ⟨x, eval_sound _ _ _ hx, eval_sound _ _ _ hy⟩
    · cases h

theorem falseB_sound {M : ℕ → Option Entry} {e : Entry} (h : falseB M e = true) :
    ¬ toyHolds M e := by
  unfold falseB at h; unfold toyHolds
  split at h
  · cases h
  · rename_i a b hs
    split at h
    · rename_i x y hx hy
      rintro ⟨v, ha, hb⟩
      have h1 := value_det (eval_sound _ _ _ hx) ha
      have h2 := value_det (eval_sound _ _ _ hy) hb
      simp only [bne_iff_ne, ne_eq] at h
      exact h (h1.trans h2.symm)
    · cases h

/-- No reading makes `False` hold. -/
theorem not_holds_false {M : ℕ → Option Entry} {e : Entry} (h : e.stmt = falseStmt) :
    ¬ toySem.Holds M e := by
  simp only [toySem, toyHolds, h, falseStmt]
  rintro ⟨v, h0, h1⟩
  cases h0; cases h1

/-! ## Deciding `WellScoped` -/

/-- `WellScoped (acc ++ es)`, decided entry by entry. -/
def wsGo : List Entry → List Entry → Bool
  | _, [] => true
  | acc, e :: es => decide (names (acc ++ [e])).Nodup &&
      e.refs.all (fun n ↦ e.names.contains n || (names acc).contains n) && wsGo (acc ++ [e]) es

theorem wsGo_sound : ∀ (es acc : List Entry), WellScoped acc → wsGo acc es = true →
    WellScoped (acc ++ es)
  | [], acc, h, _ => by simpa using h
  | e :: es, acc, h, hg => by
    simp only [wsGo, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, List.contains_iff_mem] at hg
    obtain ⟨⟨hn, hr⟩, hg⟩ := hg
    have := wsGo_sound es (acc ++ [e]) (.snoc acc e h hn hr) hg
    simpa using this

theorem WellScoped.of_decide {E : List Entry} (h : wsGo [] E = true) : WellScoped E := by
  simpa using wsGo_sound E [] .nil h

/-- Entries that mention no name are in order. -/
theorem InOrder.of_noRefs {E : List Entry} (h : ∀ e ∈ E, e.refs = []) : InOrder E := by
  intro A e B hAB n hn
  rw [h e (by simp [hAB])] at hn
  cases hn

/-! ## Deciding `openedClosed` -/

section
variable {Q : Params}

/-- `openedClosed`, decided opening by opening (`acc`: the openings before). -/
def closedGo (envN : List ℕ) : List (MarginModel.Opening Q) → List (MarginModel.Opening Q) → Bool
  | _, [] => true
  | acc, o :: os => o.sources.all (fun s ↦ o.entry.refs.all fun n ↦
        envN.contains n || o.entry.names.contains n ||
        acc.any fun o' ↦ (o'.sources.map (·.dep)).contains s.dep && o'.entry.names.contains n) &&
      closedGo envN (acc ++ [o]) os

theorem closedGo_sound (envN : List ℕ) : ∀ (os acc : List (MarginModel.Opening Q)), closedGo envN acc os = true →
    ∀ A o B, acc ++ os = A ++ o :: B → acc.length ≤ A.length → ∀ s ∈ o.sources,
      ∀ n ∈ o.entry.refs, n ∈ envN ∨ n ∈ o.entry.names ∨
        ∃ o' ∈ A, s.dep ∈ o'.sources.map (·.dep) ∧ n ∈ o'.entry.names
  | [], acc, _, A, o, B, h, hl => by
    have := congrArg List.length h; simp at this; omega
  | o0 :: os, acc, hg, A, o, B, h, hl => by
    simp only [closedGo, Bool.and_eq_true] at hg
    rcases Nat.lt_or_eq_of_le hl with hlt | heq
    · exact closedGo_sound envN os (acc ++ [o0]) hg.2 A o B (by simpa using h)
        (by simp; omega)
    · obtain ⟨rfl, h2⟩ := List.append_inj h heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj h2
      intro s hs n hn
      have := List.all_eq_true.1 (List.all_eq_true.1 hg.1 s hs) n hn
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
        Bool.and_eq_true] at this
      rcases this with (h | h) | ⟨o', ho', h1, h2⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨o', ho', h1, h2⟩)

theorem openedClosed_of_decide {inp : MarginModel.Input Q} (h : closedGo inp.envNames [] inp.opened = true) :
    inp.openedClosed :=
  fun A o B hAB ↦ closedGo_sound _ _ [] h A o B (by simpa using hAB) (Nat.zero_le _)

end

/-! ## The toy parameters -/

/-- A definition `n := body`. -/
def defn (n : ℕ) (body : Term) : Decl :=
  { name := n, stmt := .nat, body := body, isThm := false, axioms := [] }
/-- A theorem `n : a = b`, with axioms `ax` and proof `proof`. -/
def thm (n : ℕ) (a b : Term) (ax : List ℕ := []) (proof : Term := .num 0) : Decl :=
  { name := n, stmt := .eq a b, body := proof, isThm := true, axioms := ax }

/-- The environments. `sorryAx` (`0`) is an axiom of `False`, as in every Lean
environment; environment `6` also has `badAxiom`, a theorem of `False` with no axioms. -/
def sorryAx : Decl := thm 0 (.num 0) (.num 1) [0]
def piDecl : Decl := defn 100 (.num 3)
def sinDecl : Decl := defn 101 (.add (.const 100) (.num 1))
def badAxiom : Decl := thm 102 (.num 0) (.num 1)
/-- `unsafe def bad : 0 = 1 := bad`: Lean's kernel accepts it, since an `unsafe`
definition may be recursive. A correct environment may have it: A4 vouches only for safe
declarations. -/
def unsafeBad : Decl :=
  { name := 103, stmt := .eq (.num 0) (.num 1), body := .const 103, isThm := false,
    safe := false, axioms := [] }

def envDecl : Hash → ℕ → Option Decl
  | ⟨5⟩, 0 => some sorryAx
  | ⟨5⟩, 100 => some piDecl
  | ⟨5⟩, 101 => some sinDecl
  | ⟨5⟩, 103 => some unsafeBad
  | ⟨6⟩, 102 => some badAxiom
  | ⟨8⟩, 102 => some badAxiom
  | _, _ => none

/-- The toy kernels' one built-in name, `40`: they take it to be `7` without reading its
declaration (as nanoda computes `Nat.add` natively). -/
def seven : Decl := defn 40 (.num 7)

/-- How the toy kernels read names: as declared, except a declared `40`, read as `7`. -/
def kview (M : ℕ → Option Entry) (n : ℕ) : Option Entry :=
  if n = 40 ∧ (M 40).isSome then some (meaning seven) else M n

/-- A sound toy kernel. Reading names as a kernel does, it accepts any axiom (as nanoda
does in Margin's configuration), a declaration that holds, or anything whose proof
mentions a declaration of the context that states something false. It knows nothing of
axiom sets: the guest computes them. -/
def ToyAccepts (ctx : List Entry) (user : List Decl) : Prop :=
  ∀ d ∈ user, d.isAxiom = true ∨ d.safe = false ∨
    holdsB (kview (resolve (ctx ++ user.map meaning))) (meaning d) = true ∨
    ∃ n ∈ d.body.consts, ∃ y ∈ ctx, y.name = n ∧
      falseB (kview (resolve (ctx ++ user.map meaning))) y = true

/-- The parameters. Like nanoda, every kernel trusts its context: given a context that
is not well scoped, it may accept anything. Given a well-scoped one, it resolves names
(A6) and is sound (A7). -/
abbrev P : Params :=
  { Accepts := fun _ ctx user ↦
      WellScoped ctx → WellScoped (ctx ++ user.map meaning) ∧ ToyAccepts ctx user
    Ax := []
    builtins := [seven]
    envDecl := envDecl
    C := merkle hash
    leafSalt := fun a b ↦ ⟨Nat.pair a b⟩ }

abbrev Opening := MarginModel.Opening P
abbrev Input := MarginModel.Input P
abbrev Source := MarginModel.Source P

def Good0 (i : Image) : Prop := i = 7
def GoodEnv0 (e : Hash) : Prop := e = 5
def KP0 : Principal → Prop := fun _ ↦ False

/-- Every toy kernel is sound. -/
def AllSound : Kernel → Prop := fun _ ↦ True

theorem P_resolves : KernelsResolve P AllSound := fun _ _ _ _ h hws ↦ (h hws).1

/-- Completing a reading keeps the values it gives. -/
theorem value_mono {K M : ℕ → Option Entry} (hc : Completes (σ := Toy) K M) {t : Term} {v : ℕ}
    (h : Value K t v) : Value M t v := by
  induction h with
  | num k => exact .num k
  | const n e b v he hb _ ih =>
    rcases hc n e he with h | ⟨y', h, rfl⟩
    · exact .const n e b v h hb ih
    · simp [Entry.stmtOnly] at hb
  | add a b x y _ _ iha ihb => exact .add a b x y iha ihb

/-- **A9 holds for evaluated statements:** what holds of a reading holds of any
completion of it. -/
theorem holds_mono {K M : ℕ → Option Entry} (hc : Completes (σ := Toy) K M) {e : Entry}
    (h : toyHolds K e) : toyHolds M e := by
  unfold toyHolds at h ⊢
  split at h
  · trivial
  · obtain ⟨v, ha, hb⟩ := h
    exact ⟨v, value_mono hc ha, value_mono hc hb⟩

theorem falseB_mono {K M : ℕ → Option Entry} (hc : Completes (σ := Toy) K M) {e : Entry}
    (h : falseB K e = true) : ¬ toyHolds M e := by
  unfold falseB at h; unfold toyHolds
  split at h
  · cases h
  · rename_i a b hs
    split at h
    · rename_i x y hx hy
      rintro ⟨v, ha, hb⟩
      have h1 := value_det (value_mono hc (eval_sound _ _ _ hx)) ha
      have h2 := value_det (value_mono hc (eval_sound _ _ _ hy)) hb
      simp only [bne_iff_ne, ne_eq] at h
      exact h (h1.trans h2.symm)
    · cases h

/-- A completion with built-in names standard completes the toy kernels' reading. -/
theorem kview_completes {K M : ℕ → Option Entry} (hc : Completes (σ := Toy) K M) (hstd : BuiltinsStd P M) :
    Completes (σ := Toy) (kview K) M := by
  intro n y hy
  unfold kview at hy
  split at hy
  · rename_i hn
    obtain ⟨rfl, hs⟩ := hn
    cases hy
    obtain ⟨y0, hy0⟩ := Option.isSome_iff_exists.1 hs
    have hM : ∃ z, M 40 = some z := by
      rcases hc 40 y0 hy0 with h | ⟨y', h, -⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    obtain ⟨z, hz⟩ := hM
    obtain ⟨b, hb, rfl⟩ := hstd 40 z hz (by simp [Params.builtinNames, seven, defn, Decl.names])
    simp only [List.mem_singleton] at hb
    subst hb
    exact .inl hz
  · exact hc n y hy

theorem P_sound : KernelsSound P toySem AllSound := by
  intro k ctx user _ hacc hws M hcomp hstd hctx hkinds hsafe d hd hrec hax
  obtain ⟨hall, h⟩ := hacc hws
  have hcK := kview_completes hcomp hstd
  rcases h d hd with h | h | h | ⟨n, hn, y, hy, rfl, hf⟩
  · simp [hkinds d hd] at h
  · simp [hsafe d hd] at h
  · exact holds_mono hcK (holdsB_sound h)
  · have hK : resolve (ctx ++ user.map meaning) y.name = some y :=
      resolve_of_mem hall.nodup (List.mem_append_left _ hy) (by simp [Entry.names])
    have hsub : y.axioms ⊆ P.Ax := fun a ha ↦ hax (hrec (by
      simp only [axiomsOf, List.mem_append, List.mem_flatMap]
      exact .inr ⟨y.name, by simp [Decl.refs, hn], by simp [hK, ha]⟩))
    rcases hcomp y.name y hK with hM | ⟨y', hM, rfl⟩
    · exact (falseB_mono hcK hf (hctx y hy y hM hsub)).elim
    · exact (falseB_mono hcK hf (hctx _ hy y' hM hsub)).elim

theorem P_envs_correct : EnvsCorrect P toySem GoodEnv0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro e n d rfl h hsafe hax
    simp only [envDecl] at h
    split at h <;> cases h
    · exact absurd (hax (a := 0) (by simp [sorryAx, thm])) (by simp)
    all_goals simp_all [toySem, toyHolds, meaning, piDecl, sinDecl, unsafeBad, defn]
  · simp
  · rintro e n d rfl h hb
    simp only [Params.builtinNames, seven, defn, Decl.names, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_singleton] at hb
    subst hb
    simp [envDecl] at h
  · rintro e n d rfl h m hm
    simp only [envDecl] at h
    split at h <;> cases h <;>
      simp_all [meaning, Entry.refs, Stmt.consts, Term.consts, sorryAx, piDecl, sinDecl, thm,
        unsafeBad, defn, envDecl]

/-! ## Lists and verifiers -/

/-- The honest lists: image `7` and environment `5` of format version `1`, and image `9`
and environment `8` of version `2` (correct for their own version, which A4 lets list
key signs; to version `1`, `9` is any image, and `8` holds `badAxiom`). -/
def L0 : TrustLists :=
  { sequence := 0, notAfter := 1, checkers := [⟨7, [0], 1, [], .accepted⟩, ⟨9, [0], 2, [], .accepted⟩],
    envs := [⟨5, 1, [0], .accepted⟩, ⟨8, 2, [0], .accepted⟩] }

/-- The verifier: format version `1`; Margin's list key is `2`; it uses the manifest and
pins nothing; requires kernel `0`. -/
def V0 : Policy := { listKey := 2, minSeq := 0, require := [[0]], envRequire := [[0]], format := 1 }

/-- A verifier with `--recheck`: no manifest; its operator computed image `7` and
environment `5` again and pinned them. -/
def VR : Policy :=
  { V0 with useManifest := false, pinnedImages := [⟨7, [0], 1, [], .accepted⟩],
            pinnedEnvs := [⟨5, 1, [0], .accepted⟩] }

/-- A4 holds for `VR` whatever anyone signs: it trusts only its pinned entries. -/
theorem lists_trusted_recheck {Ap : Principal → Msg → Prop} : TrustedLists KP0 Ap Good0 GoodEnv0 VR :=
  ⟨by simp [ListOK, VR, V0, Good0, GoodEnv0], fun h ↦ by simp [VR] at h⟩

/-- What honest principals sign in the sanity checks: the list key `2` signs `L0`, and
`extra`. -/
def Ap (extra : Principal → Msg → Prop) (a : Principal) (m : Msg) : Prop :=
  (a = 2 ∧ m = .lists L0) ∨ extra a m

/-- A4 holds if `extra` makes the list key `2` sign nothing else, for a verifier of
version `1` with list key `2` that pins nothing. -/
theorem lists_trusted (V : Policy) (hk : V.listKey = 2) (hf : V.format = 1)
    (hpi : V.pinnedImages = []) (hpe : V.pinnedEnvs = [])
    {extra : Principal → Msg → Prop} (hx : ∀ m, ¬ extra 2 m) :
    TrustedLists KP0 (Ap extra) Good0 GoodEnv0 V := by
  refine ⟨by simp [ListOK, hpi, hpe], fun _ ↦ ⟨by simp [KP0], fun L hap ↦ ?_⟩⟩
  rw [hk] at hap
  rcases hap with ⟨-, h⟩ | h
  · cases h; simp [ListOK, L0, Good0, GoodEnv0, hf]
  · exact (hx _ h).elim

/-- The toy setting: parameters `P`, image `7`, environment `5`, nobody compromised, the
honest signers `Ap extra`, and verifier `V`. -/
def toySetting (extra : Principal → Msg → Prop) (V : Policy) : Setting Toy :=
  { P := P, Good := Good0, GoodEnv := GoodEnv0, KP := KP0, Ap := Ap extra, V := V }

/-- **The assumptions hold together**, for the toy semantics and kernels, for a verifier
of version `1` with list key `2` that pins nothing and has a policy clause `c`, if `extra`
makes the list key sign nothing else. -/
theorem toy_assumptions (V : Policy) (hk : V.listKey = 2) (hf : V.format = 1)
    (hpi : V.pinnedImages = []) (hpe : V.pinnedEnvs = []) {c : List Kernel}
    (hc : c ∈ V.require) {extra : Principal → Msg → Prop} (hx : ∀ m, ¬ extra 2 m) :
    Assumptions (toySetting extra V) toySem AllSound where
  lists := lists_trusted V hk hf hpi hpe hx
  envs_correct := P_envs_correct
  kernels_resolve := P_resolves
  kernels_sound := P_sound
  sound_policy := ⟨c, hc, fun _ _ ↦ trivial⟩
  meaning_local := toy_local

end MarginModel.Sanity
