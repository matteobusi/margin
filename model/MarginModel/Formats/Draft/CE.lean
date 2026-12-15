/-
# Formats, draft: CE for Lean declarations

**Not normative.** The protocol fixes only what CE must satisfy (`DeclForm` and
`Codec`, in `Hash.lean`); the bytes of CE are fixed with `margin-core`, in the Aeneas
phase, shaped to the types the implementation has. This draft shows the requirements
can be met, and is a starting point.

It encodes what Lean's kernel checks: names, universe levels, expressions and
declarations, in the form a kernel receives them (`Lean.Declaration`), plus the statement
form `stmt` that `header(d)` gives. Each type is a tag byte and its fields, in order.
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
import MarginModel.Formats.Hash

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

/-- A literal. -/
inductive Literal where
  | natVal : ℕ → Literal
  | strVal : String → Literal
  deriving DecidableEq, Repr

instance : Codec Literal where
  enc
    | .natVal n => 0 :: Codec.enc n
    | .strVal s => 1 :: Codec.enc s
  unamb {a a' r r'} h := by cases a <;> cases a' <;> peel <;> simp_all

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

/-- A declaration, as a kernel receives it, or its statement form (`stmt`). `all` lists
the names of the mutual block a definition was elaborated in (one name if none). -/
inductive Decl where
  | «axiom» : ConstVal → (isUnsafe : Bool) → Decl
  | defn : ConstVal → (value : Expr) → Hints → Safety → (all : List Name) → Decl
  | thm : ConstVal → (value : Expr) → (all : List Name) → Decl
  | «opaque» : ConstVal → (value : Expr) → (isUnsafe : Bool) → (all : List Name) → Decl
  | quot : Decl
  | induct : (lparams : List Name) → (nparams : ℕ) → List IndType → (isUnsafe : Bool) → Decl
  | stmt : ConstVal → Decl
  deriving DecidableEq, Repr

def Decl.enc : Decl → Bytes
  | .axiom c u => 0 :: (Codec.enc c ++ Codec.enc u)
  | .defn c v h s all => 1 :: (Codec.enc c ++ Codec.enc v ++ Codec.enc h ++ Codec.enc s ++
      Codec.enc all)
  | .thm c v all => 2 :: (Codec.enc c ++ Codec.enc v ++ Codec.enc all)
  | .opaque c v u all => 3 :: (Codec.enc c ++ Codec.enc v ++ Codec.enc u ++ Codec.enc all)
  | .quot => [4]
  | .induct ls n ts u => 5 :: (Codec.enc ls ++ Codec.enc n ++ Codec.enc ts ++ Codec.enc u)
  | .stmt c => 6 :: Codec.enc c

instance : Codec Decl where
  enc := Decl.enc
  unamb {a a' r r'} h := by
    cases a <;> cases a' <;> simp only [Decl.enc] at h <;> peel <;> simp_all

/-- `header(d)`: the statement form of a theorem, a safe definition or a safe opaque
constant; `d` itself otherwise. -/
def Decl.header : Decl → Decl
  | .thm c _ _ => .stmt c
  | .defn c _ _ .safe _ => .stmt c
  | .opaque c _ false _ => .stmt c
  | d => d

/-- `entry(d)`: what a public leaf shows. A theorem as its statement, anything else in
full. -/
def Decl.entry : Decl → Decl
  | .thm c _ _ => .stmt c
  | d => d

/-- `key(d)`: the first name `d` defines (`Quot` for `quot`; the first type of a block). -/
def Decl.key : Decl → Name
  | .axiom c _ | .defn c _ _ _ _ | .thm c _ _ | .opaque c _ _ _ | .stmt c => c.name
  | .quot => .str .anonymous "Quot"
  | .induct _ _ (t :: _) _ => t.name
  | .induct _ _ [] _ => .anonymous

instance : DeclForm Name Decl := ⟨Decl.key, Decl.header, Decl.entry⟩

/-- The reduction of A2 applies to this CE. -/
example (sha : Bytes → Digest) (l l' : Leaf Name Decl) (h : leafHash sha l = leafHash sha l') :
    l = l' ∨ Collision sha := leaf_inj h

/-! ## Test vectors -/

/-- `Nat`. -/
def natName : Name := .str .anonymous "Nat"

example : enc natName = [0x01, 0x00, 0x03, 0x4e, 0x61, 0x74] := by decide +kernel

-- `axiom Nat : Type`: tag 0, then `ConstVal` (name, no universe parameters,
-- `Sort (succ zero)`), then `isUnsafe = false`.
example : enc (Decl.axiom ⟨natName, [], .sort (.succ .zero)⟩ false) =
    [0x00, 0x01, 0x00, 0x03, 0x4e, 0x61, 0x74, 0x00, 0x01, 0x01, 0x00, 0x00] := by
  decide +kernel

end MarginModel.Formats.Draft
