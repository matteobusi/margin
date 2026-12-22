/-
# Formats, draft: CE for Lean declarations

**The bytes are not normative.** The protocol fixes only what CE must satisfy (`DeclForm`
and `Codec`, in `Hash.lean`); the bytes of CE are fixed with `margin-core`, in the Aeneas
phase, shaped to the types the implementation has. This draft shows the requirements
can be met, and is a starting point.

**`Expr.refs`, `Decl.refs`, `Decl.assumed` and `Decl.names` (for non-nested
declarations) are normative.** They are about Lean's syntax trees, not
bytes: whatever the bytes, a CE's `exprRefs` and `refs` return these names (a CE with
`refs` always empty meets the `DeclForm` laws, and every closure check is then vacuous;
one whose `assumed` leaves out axioms meets them too, and `ax(d)` then misses them).

It encodes what Lean's kernel checks: names, universe levels, expressions and
declarations, in the form a kernel receives them (`Lean.Declaration`), plus the statement
form `stmt` that `header(d)` gives, which keeps the declaration's kind. Each type is a tag byte and its fields, in order.
Left out: `mdata` (kernels ignore it), free and meta variables, and `mutualDefnDecl`
(only for unsafe and partial definitions, exported one at a time). Recursors are not
encoded: kernels generate them from an `induct` declaration.

| Tag | `Name` | `Level` | `Expr` | `Decl` |
|---|---|---|---|---|
| 0 | `anonymous` | `zero` | `bvar` | `axiom` |
| 1 | `str` | `succ` | `sort` | `defn` |
| 2 | `num` | `max` | `const` | `thm` |
| 3 | | `imax` | `app` | `opaque` |
| 4 | | `param` | `lam` | `quot` |
| 5 | | | `forallE` | `induct` |
| 6 | | | `letE` | `stmt` |
| 7 | | | `lit` | |
| 8 | | | `proj` | |
-/
module

public import MarginModel.Concrete.Formats.Hash
public import Mathlib.Data.Nat.Digits.Lemmas

@[expose] public section

namespace MarginModel.Formats.Draft

/-! ## Names -/

/-- A Lean name. -/
inductive Name where
  | anonymous : Name
  | str : Name → String → Name
  | num : Name → ℕ → Name
  deriving DecidableEq, Repr

def Name.enc : Name → Bytes
  | .anonymous => [0]
  | .str p s => 1 :: (p.enc ++ Codec.enc s)
  | .num p n => 2 :: (p.enc ++ Codec.enc n)

theorem Name.unamb {a a' : Name} {r r' : Bytes} (h : a.enc ++ r = a'.enc ++ r') :
    a = a' ∧ r = r' := by
  induction a generalizing a' r r' with
  | anonymous => cases a' <;> simp_all [Name.enc]
  | str p s ih =>
    cases a' <;> simp only [Name.enc] at h <;> peel
    simp only [iff_of ih, enc_append_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | num p n ih =>
    cases a' <;> simp only [Name.enc] at h <;> peel
    simp only [iff_of ih, enc_append_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; simp

instance : Codec Name := ⟨Name.enc, Name.unamb⟩

/-! ## Universe levels -/

/-- A universe level. -/
inductive Level where
  | zero : Level
  | succ : Level → Level
  | max : Level → Level → Level
  | imax : Level → Level → Level
  | param : Name → Level
  deriving DecidableEq, Repr

def Level.enc : Level → Bytes
  | .zero => [0]
  | .succ l => 1 :: l.enc
  | .max a b => 2 :: (a.enc ++ b.enc)
  | .imax a b => 3 :: (a.enc ++ b.enc)
  | .param n => 4 :: Codec.enc n

theorem Level.unamb {a a' : Level} {r r' : Bytes} (h : a.enc ++ r = a'.enc ++ r') :
    a = a' ∧ r = r' := by
  induction a generalizing a' r r' with
  | zero => cases a' <;> simp_all [Level.enc]
  | succ l ih =>
    cases a' <;> simp only [Level.enc] at h <;> peel
    obtain ⟨rfl, rfl⟩ := ih h; simp
  | max a b iha ihb =>
    cases a' <;> simp only [Level.enc] at h <;> peel
    simp only [iff_of iha, iff_of ihb] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | imax a b iha ihb =>
    cases a' <;> simp only [Level.enc] at h <;> peel
    simp only [iff_of iha, iff_of ihb] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | param n =>
    cases a' <;> simp only [Level.enc] at h <;> peel
    simp_all

instance : Codec Level := ⟨Level.enc, Level.unamb⟩

/-! ## Expressions -/

/-- How a binder is shown. It does not change what a term means; it is encoded so that a
declaration hash fixes how its statement reads. -/
inductive BinderInfo where
  | default | implicit | strictImplicit | instImplicit
  deriving DecidableEq, Repr

instance : Codec BinderInfo where
  enc
    | .default => [0] | .implicit => [1] | .strictImplicit => [2] | .instImplicit => [3]
  unamb {a a' r r'} h := by cases a <;> cases a' <;> simp_all

/-- The digits of `n` in base 256, low first, with no zero at the end: how the number of a
literal, which can be large, is encoded (as a list of bytes). -/
def natBytes (n : ℕ) : Bytes := (Nat.digits 256 n).map Nat.toUInt8

theorem natBytes_inj : Function.Injective natBytes := by
  intro m n h
  have : ∀ {l l' : List ℕ}, (∀ d ∈ l, d < 256) → (∀ d ∈ l', d < 256) →
      l.map Nat.toUInt8 = l'.map Nat.toUInt8 → l = l' := by
    intro l
    induction l with
    | nil => intro l' _ _ h; simpa using h
    | cons a l ih =>
      intro l' h1 h2 h
      cases l' with
      | nil => simp at h
      | cons b l' =>
        simp only [List.map_cons, List.cons.injEq, List.forall_mem_cons] at h h1 h2
        rw [toUInt8_inj h1.1 h2.1 h.1, ih h1.2 h2.2 h.2]
  exact Nat.digits_inj_iff.1 (this (fun _ h ↦ Nat.digits_lt_base (by norm_num) h)
    (fun _ h ↦ Nat.digits_lt_base (by norm_num) h) h)

/-- A literal. -/
inductive Literal where
  | natVal : ℕ → Literal
  | strVal : String → Literal
  deriving DecidableEq, Repr

instance : Codec Literal where
  enc
    | .natVal n => 0 :: Codec.enc (natBytes n)
    | .strVal s => 1 :: Codec.enc s
  unamb {a a' r r'} h := by
    cases a <;> cases a' <;> peel <;> simp_all [natBytes_inj.eq_iff]

/-- An expression, as the kernel sees it. -/
inductive Expr where
  | bvar : ℕ → Expr
  | sort : Level → Expr
  | const : Name → List Level → Expr
  | app : Expr → Expr → Expr
  | lam : Name → Expr → Expr → BinderInfo → Expr
  | forallE : Name → Expr → Expr → BinderInfo → Expr
  | letE : Name → Expr → Expr → Expr → Bool → Expr
  | lit : Literal → Expr
  | proj : Name → ℕ → Expr → Expr
  deriving DecidableEq, Repr

def Expr.enc : Expr → Bytes
  | .bvar i => 0 :: Codec.enc i
  | .sort l => 1 :: Codec.enc l
  | .const n us => 2 :: (Codec.enc n ++ Codec.enc us)
  | .app f a => 3 :: (f.enc ++ a.enc)
  | .lam n t b bi => 4 :: (Codec.enc n ++ t.enc ++ b.enc ++ Codec.enc bi)
  | .forallE n t b bi => 5 :: (Codec.enc n ++ t.enc ++ b.enc ++ Codec.enc bi)
  | .letE n t v b nd => 6 :: (Codec.enc n ++ t.enc ++ v.enc ++ b.enc ++ Codec.enc nd)
  | .lit l => 7 :: Codec.enc l
  | .proj s i e => 8 :: (Codec.enc s ++ Codec.enc i ++ e.enc)

theorem Expr.unamb {a a' : Expr} {r r' : Bytes} (h : a.enc ++ r = a'.enc ++ r') :
    a = a' ∧ r = r' := by
  induction a generalizing a' r r' with
  | bvar | sort | const | lit =>
    cases a' <;> simp only [Expr.enc] at h <;> peel
    simp_all
  | app f x ihf ihx =>
    cases a' <;> simp only [Expr.enc] at h <;> peel
    simp only [iff_of ihf, iff_of ihx] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | lam n t b bi iht ihb | forallE n t b bi iht ihb =>
    cases a' <;> simp only [Expr.enc] at h <;> peel
    simp only [iff_of iht, iff_of ihb, enc_append_eq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; simp
  | letE n t v b nd iht ihv ihb =>
    cases a' <;> simp only [Expr.enc] at h <;> peel
    simp only [iff_of iht, iff_of ihv, iff_of ihb, enc_append_eq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; simp
  | proj s i e ih =>
    cases a' <;> simp only [Expr.enc] at h <;> peel
    simp only [iff_of ih] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp

instance : Codec Expr := ⟨Expr.enc, Expr.unamb⟩

/-! ## Declarations -/

/-- Name, universe parameters and type: what every constant has. -/
structure ConstVal where
  name : Name
  lparams : List Name
  type : Expr
  deriving DecidableEq, Repr

instance : Codec ConstVal where
  enc c := Codec.enc c.name ++ Codec.enc c.lparams ++ Codec.enc c.type
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp

/-- How a definition unfolds. -/
inductive Hints where
  | opaque | abbrev | regular : UInt32 → Hints
  deriving DecidableEq, Repr

instance : Codec Hints where
  enc | .opaque => [0] | .abbrev => [1] | .regular h => 2 :: Codec.enc h
  unamb {a a' r r'} h := by cases a <;> cases a' <;> peel <;> simp_all

/-- Safety of a definition. -/
inductive Safety where
  | safe | «unsafe» | «partial»
  deriving DecidableEq, Repr

instance : Codec Safety where
  enc | .safe => [0] | .unsafe => [1] | .partial => [2]
  unamb {a a' r r'} h := by cases a <;> cases a' <;> simp_all

/-- A constructor: its name and type. -/
structure Ctor where
  name : Name
  type : Expr
  deriving DecidableEq, Repr

instance : Codec Ctor where
  enc c := Codec.enc c.name ++ Codec.enc c.type
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl⟩ := h; simp

/-- A type of an inductive block, with its constructors. -/
structure IndType where
  name : Name
  type : Expr
  ctors : List Ctor
  deriving DecidableEq, Repr

instance : Codec IndType where
  enc t := Codec.enc t.name ++ Codec.enc t.type ++ Codec.enc t.ctors
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp

/-- The kind a statement form keeps. -/
inductive StmtKind where
  | thm | defn | «opaque»
  deriving DecidableEq, Repr

instance : Codec StmtKind where
  enc | .thm => [0] | .defn => [1] | .opaque => [2]
  unamb {a a' r r'} h := by cases a <;> cases a' <;> simp_all

/-- A declaration, as a kernel receives it, or its statement form (`stmt`), which keeps its
kind. `all` lists the names of the mutual block a definition was elaborated in (one name
if none). -/
inductive Decl where
  | «axiom» : ConstVal → (isUnsafe : Bool) → Decl
  | defn : ConstVal → (value : Expr) → Hints → Safety → (all : List Name) → Decl
  | thm : ConstVal → (value : Expr) → (all : List Name) → Decl
  | «opaque» : ConstVal → (value : Expr) → (isUnsafe : Bool) → (all : List Name) → Decl
  | quot : Decl
  | induct : (lparams : List Name) → (nparams : ℕ) → List IndType → (isUnsafe : Bool) → Decl
  | stmt : StmtKind → ConstVal → Decl
  deriving DecidableEq, Repr

def Decl.enc : Decl → Bytes
  | .axiom c u => 0 :: (Codec.enc c ++ Codec.enc u)
  | .defn c v h s all => 1 :: (Codec.enc c ++ Codec.enc v ++ Codec.enc h ++ Codec.enc s ++
      Codec.enc all)
  | .thm c v all => 2 :: (Codec.enc c ++ Codec.enc v ++ Codec.enc all)
  | .opaque c v u all => 3 :: (Codec.enc c ++ Codec.enc v ++ Codec.enc u ++ Codec.enc all)
  | .quot => [4]
  | .induct ls n ts u => 5 :: (Codec.enc ls ++ Codec.enc n ++ Codec.enc ts ++ Codec.enc u)
  | .stmt k c => 6 :: (Codec.enc k ++ Codec.enc c)

instance : Codec Decl where
  enc := Decl.enc
  unamb {a a' r r'} h := by
    cases a <;> cases a' <;> simp only [Decl.enc] at h <;> peel <;> simp_all

/-- `header(d)`: the statement form of a theorem, a safe definition or a safe opaque
constant; `d` itself otherwise. -/
def Decl.header : Decl → Decl
  | .thm c _ _ => .stmt .thm c
  | .defn c _ _ .safe _ => .stmt .defn c
  | .opaque c _ false _ => .stmt .opaque c
  | d => d

/-- `entry(d)`: what a leaf shows. A theorem as its statement, anything else in full. -/
def Decl.entry : Decl → Decl
  | .thm c _ _ => .stmt .thm c
  | d => d

def StmtKind.kind : StmtKind → Kind
  | .thm => .thm | .defn => .defn | .opaque => .opaque

/-- The kind: of a theorem, safe definition or safe opaque, or of a statement form. -/
def Decl.kind : Decl → Kind
  | .thm .. => .thm
  | .defn _ _ _ .safe _ => .defn
  | .opaque _ _ false _ => .opaque
  | .stmt k _ => k.kind
  | _ => .other

/-- Universe parameters and type (a block's or `Quot`'s: none, `Sort 0`; they have no
statement form). -/
def Decl.levels : Decl → List Name
  | .axiom c _ | .defn c _ _ _ _ | .thm c _ _ | .opaque c _ _ _ | .stmt _ c => c.lparams
  | .quot => []
  | .induct ls _ _ _ => ls

def Decl.type : Decl → Expr
  | .axiom c _ | .defn c _ _ _ _ | .thm c _ _ | .opaque c _ _ _ | .stmt _ c => c.type
  | _ => .sort .zero

def Decl.isStmt : Decl → Bool
  | .stmt .. => true
  | _ => false

/-- An axiom or a statement form: what a kernel takes without checking. -/
def Decl.assumed : Decl → Bool
  | .axiom .. | .stmt .. => true
  | _ => false

/-- Safe: a definition whose safety is `safe`, or any other declaration not marked
`unsafe`. (A statement form is only made of a theorem, a safe definition or a safe
opaque constant.) -/
def Decl.safe : Decl → Bool
  | .axiom _ u | .opaque _ _ u _ | .induct _ _ _ u => !u
  | .defn _ _ _ s _ => s == .safe
  | .thm .. | .quot | .stmt .. => true

def quotName : Name := .str .anonymous "Quot"

/-- `names(d)`. For a block: its types, their constructors, their recursors. (This draft
has no nested blocks, whose auxiliary recursors `T.rec_1`, … come last.) -/
def Decl.names : Decl → List Name
  | .axiom c _ | .defn c _ _ _ _ | .thm c _ _ | .opaque c _ _ _ | .stmt _ c => [c.name]
  | .quot => [quotName, .str quotName "mk", .str quotName "lift", .str quotName "ind"]
  | .induct _ _ ts _ => ts.map (·.name) ++ ts.flatMap (·.ctors.map (·.name)) ++
      ts.map (.str ·.name "rec")

/-- `key(d)`: the first name `d` defines. -/
def Decl.key (d : Decl) : Name := d.names.headD .anonymous

def natName : Name := .str .anonymous "Nat"
def stringName : Name := .str .anonymous "String"
def eqName : Name := .str .anonymous "Eq"

/-- The names an expression mentions: constants, the structures of projections, and the
types of literals. -/
def Expr.refs : Expr → List Name
  | .bvar _ | .sort _ => []
  | .const n _ => [n]
  | .app f a => f.refs ++ a.refs
  | .lam _ t b _ | .forallE _ t b _ => t.refs ++ b.refs
  | .letE _ t v b _ => t.refs ++ v.refs ++ b.refs
  | .lit (.natVal _) => [natName]
  | .lit (.strVal _) => [stringName]
  | .proj s _ e => s :: e.refs

/-- `refs(d)`: in its type, value and proof (not `all`); a block's types and constructor
types, without the block's own names; `Quot`'s, `Eq`. -/
def Decl.refs : Decl → List Name
  | .axiom c _ | .stmt _ c => c.type.refs
  | .defn c v _ _ _ | .thm c v _ | .opaque c v _ _ => c.type.refs ++ v.refs
  | .quot => [eqName]
  | d@(.induct _ _ ts _) => (ts.flatMap fun t ↦ t.type.refs ++ t.ctors.flatMap (·.type.refs)).filter
      (· ∉ d.names)

/-- `body(d)`: a value or proof; a block's types and constructor types. -/
def Decl.body : Decl → List Expr
  | .defn _ v _ _ _ | .thm _ v _ | .opaque _ v _ _ => [v]
  | .induct _ _ ts _ => ts.flatMap fun t ↦ t.type :: t.ctors.map (·.type)
  | _ => []

/-- A statement form is the kind, key, universe parameters and type. -/
theorem Decl.header_eq (d : Decl) (h : d.kind ≠ .other) :
    ∃ k : StmtKind, k.kind = d.kind ∧ d.header = .stmt k ⟨d.key, d.levels, d.type⟩ := by
  cases d with
  | defn c v hs s all =>
    cases s <;> simp_all [Decl.kind, Decl.header, Decl.key, Decl.names, Decl.levels, Decl.type,
      StmtKind.kind]
  | «opaque» c v u all =>
    cases u <;> simp_all [Decl.kind, Decl.header, Decl.key, Decl.names, Decl.levels, Decl.type,
      StmtKind.kind]
  | thm c v all => exact ⟨.thm, rfl, by simp [Decl.header, Decl.key, Decl.names, Decl.levels, Decl.type]⟩
  | stmt k c => exact ⟨k, rfl, by cases k <;> simp [Decl.header, Decl.key, Decl.names, Decl.levels, Decl.type]⟩
  | _ => simp [Decl.kind] at h

instance : DeclForm Name Expr Decl where
  key := Decl.key
  names := Decl.names
  refs := Decl.refs
  levels := Decl.levels
  type := Decl.type
  kind := Decl.kind
  body := Decl.body
  exprRefs := Expr.refs
  header := Decl.header
  entry := Decl.entry
  isStmt := Decl.isStmt
  assumed := Decl.assumed
  safe := Decl.safe
  key_header d := by
    cases d with
    | defn c v h s all => cases s <;> rfl
    | «opaque» c v u all => cases u <;> rfl
    | _ => rfl
  key_entry d := by cases d <;> rfl
  names_header d := by
    cases d with
    | defn c v h s all => cases s <;> rfl
    | «opaque» c v u all => cases u <;> rfl
    | _ => rfl
  names_entry d := by cases d <;> rfl
  kind_header d := by
    cases d with
    | defn c v h s all => cases s <;> rfl
    | «opaque» c v u all => cases u <;> rfl
    | _ => rfl
  kind_entry d := by cases d <;> rfl
  header_stmt d h := by
    cases d with
    | defn c v h s all => cases s <;> simp_all [Decl.kind, Decl.header, Decl.isStmt]
    | «opaque» c v u all => cases u <;> simp_all [Decl.kind, Decl.header, Decl.isStmt]
    | _ => simp_all [Decl.kind, Decl.header, Decl.isStmt]
  header_other d h := by
    cases d with
    | defn c v h s all => cases s <;> simp_all [Decl.kind, Decl.header]
    | «opaque» c v u all => cases u <;> simp_all [Decl.kind, Decl.header]
    | stmt k c => cases k <;> simp_all [Decl.kind, StmtKind.kind]
    | _ => simp_all [Decl.kind, Decl.header]
  header_det d d' h hk hl ht hkd := by
    obtain ⟨k, hk1, hd⟩ := Decl.header_eq d h
    obtain ⟨k', hk2, hd'⟩ := Decl.header_eq d' (hkd ▸ h)
    have hkk : k.kind = k'.kind := by rw [hk1, hk2]; exact hkd
    have : k = k' := by cases k <;> cases k' <;> simp only [StmtKind.kind, reduceCtorEq] at hkk ⊢
    show d.header = d'.header
    rw [hd, hd', this]
    simp_all [Decl.key]
  stmt_fixed d h := by cases d <;> simp_all [Decl.isStmt, Decl.header, Decl.entry]
  refs_header d := by
    cases d with
    | defn c v h s all => cases s <;> simp [Decl.header, Decl.refs]
    | «opaque» c v u all => cases u <;> simp [Decl.header, Decl.refs]
    | thm c v all => simp [Decl.header, Decl.refs]
    | _ => exact List.Subset.refl _
  entry_thm d := by
    cases d with
    | defn c v h s all => cases s <;> rfl
    | «opaque» c v u all => cases u <;> rfl
    | stmt k c => cases k <;> rfl
    | _ => rfl
  body_stmt d h := by cases d <;> simp_all [Decl.isStmt, Decl.body]
  thm_any_proof d p h := by
    cases d with
    | thm c v all => exact ⟨.thm c p all, rfl, rfl, rfl, rfl, rfl⟩
    | stmt k c =>
      cases k <;> simp only [Decl.kind, StmtKind.kind, reduceCtorEq] at h
      exact ⟨.thm c p [], rfl, rfl, rfl, rfl, rfl⟩
    | defn c v hs s all => cases s <;> simp [Decl.kind] at h
    | «opaque» c v u all => cases u <;> simp [Decl.kind] at h
    | _ => simp [Decl.kind] at h
  refs_complete d n hn hnot := by
    cases d with
    | induct ls k ts u =>
      simp only [Decl.refs, List.mem_filter, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not]
      refine ⟨?_, hnot⟩
      simp only [Decl.type, Decl.body, List.flatMap_cons, Expr.refs, List.nil_append,
        List.mem_flatMap, List.mem_cons, List.mem_map] at hn ⊢
      obtain ⟨e, ⟨t, ht, he⟩, hne⟩ := hn
      refine ⟨t, ht, ?_⟩
      rcases he with rfl | ⟨c, hc, rfl⟩
      · exact List.mem_append_left _ hne
      · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, hne⟩)
    | _ => simp_all [Decl.refs, Decl.type, Decl.body, Expr.refs]
  assumed_stmt d h := by cases d <;> simp_all [Decl.isStmt, Decl.assumed]
  assumed_kind d h := by cases d <;> simp_all [Decl.isStmt, Decl.assumed, Decl.kind]
  safe_header d := by
    cases d with
    | defn c v h s all => cases s <;> rfl
    | «opaque» c v u all => cases u <;> rfl
    | thm c v all => rfl
    | _ => rfl
  names_key d := by
    unfold Decl.key
    cases h : Decl.names d with
    | nil => exact .inl rfl
    | cons a t => exact .inr rfl

/-- The reduction of A5 applies to this CE. -/
example (sha : Bytes → Digest) (l l' : Leaf Name Decl) (h : leafHash sha l = leafHash sha l') :
    l = l' ∨ CollisionIn sha (l.inputs sha ∪ l'.inputs sha) := leaf_inj h

/-! ## Test vectors -/

example : enc natName = [0x01, 0x00, 0x03, 0x4e, 0x61, 0x74] := by decide +kernel

-- `axiom Nat : Type`: tag 0, then `ConstVal` (name, no universe parameters,
-- `Sort (succ zero)`), then `isUnsafe = false`.
example : enc (Decl.axiom ⟨natName, [], .sort (.succ .zero)⟩ false) =
    [0x00, 0x01, 0x00, 0x03, 0x4e, 0x61, 0x74, 0x00, 0x01, 0x01, 0x00, 0x00] := by
  decide +kernel

-- The literal `300`: tag 0, then its two digits in base 256.
example : enc (Literal.natVal 300) = [0x00, 0x02, 0x2c, 0x01] := by
  have : natBytes 300 = [0x2c, 0x01] := by simp [natBytes]
  show 0 :: enc (natBytes 300) = _
  rw [this]; decide +kernel

end MarginModel.Formats.Draft
