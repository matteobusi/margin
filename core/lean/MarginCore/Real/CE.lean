/-
# The real host: declarations, and their bytes

The types of `core/src/ce.rs`, as Aeneas translates them, as declarations of layer 3's
formats:

* **`DeclForm Name Expr Decl`**: what a declaration is called, defines and mentions, its
  statement form and its entry. The definitions are those of the model's
  `Formats/Draft/CE.lean`, on the Rust types;
* `Codec`: their bytes, in the same order. A text is the bytes of its UTF-8 form.

`core/src/encode.rs` and `core/src/ce.rs` compute these: `Proofs/Encode.lean` and
`Proofs/Syntax.lean`.
-/
module

public import MarginCore.Extracted
public import MarginModel.Concrete.Formats.Journal

@[expose] public section

namespace MarginCore

open Aeneas Aeneas.Std
open MarginModel MarginModel.Formats
open margin_core.ce

/-! ## Bytes -/

/-- A byte of the core. -/
def byte (b : Std.U8) : UInt8 := UInt8.ofNat b.val

theorem byte_inj : Function.Injective byte := by
  intro a b h
  have := toUInt8_inj (a := a.val) (b := b.val) (by scalar_tac) (by scalar_tac) (by simpa [byte] using h)
  scalar_tac

def toBytes (l : List Std.U8) : Bytes := l.map byte

theorem toBytes_inj : Function.Injective toBytes := List.map_injective_iff.2 byte_inj

@[simp] theorem toBytes_nil : toBytes [] = [] := rfl
@[simp] theorem toBytes_append (a b : List Std.U8) : toBytes (a ++ b) = toBytes a ++ toBytes b := List.map_append
@[simp] theorem toBytes_length (a : List Std.U8) : (toBytes a).length = a.length := List.length_map _

theorem array_val_inj {α : Type} {n : Usize} {a b : Array α n} (h : a.val = b.val) : a = b :=
  (Std.Array.eq_iff a b).2 h

/-- A digest of the core, as one of the formats. -/
def dg (d : Array Std.U8 32#usize) : Digest := ⟨toBytes d.val, by simp⟩

theorem dg_inj : Function.Injective dg := by
  intro a b h
  exact array_val_inj (toBytes_inj (congrArg Subtype.val h))

/-- A type is encoded as what `f` reads of it, if `f` tells its values apart. -/
@[reducible] def codecOf {α β : Type} [Codec β] (f : α → β) (hf : Function.Injective f) : Codec α where
  enc a := enc (f a)
  unamb h := by obtain ⟨h1, h2⟩ := Codec.unamb h; exact ⟨hf h1, h2⟩

theorem vec_val_inj {α : Type} : Function.Injective fun v : alloc.vec.Vec α ↦ v.val := by
  intro v w h
  cases v; cases w
  simp only [alloc.vec.Vec.mk.injEq]
  exact Slice.ext _ _ h

instance {α : Type} [Codec α] : Codec (alloc.vec.Vec α) := codecOf (·.val) vec_val_inj
instance {n : Usize} : Codec (Array Std.U8 n) where
  enc a := toBytes a.val
  unamb {a a' r r'} h := by
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    exact ⟨array_val_inj (toBytes_inj h1), h2⟩
instance : Codec Std.U8 := codecOf byte byte_inj
instance : Codec Std.U64 := codecOf (·.val) fun _ _ h ↦ by scalar_tac
instance : Codec Std.U32 := codecOf (fun x ↦ UInt32.ofNat x.val) fun x y h ↦ by
  have := congrArg UInt32.toNat h
  simp only [UInt32.toNat_ofNat'] at this
  scalar_tac

/-- A byte of the formats. -/
def ofByte (b : UInt8) : Std.U8 := ⟨b.toBitVec⟩

@[simp] theorem byte_ofByte (b : UInt8) : byte (ofByte b) = b := by
  simp only [byte, ofByte]
  exact UInt8.ofNat_toNat

/-- The text `s`. (All texts of the core are short.) -/
def text (s : String) : alloc.vec.Vec Std.U8 :=
  if h : ((utf8 s).map ofByte).length ≤ Usize.max then ⟨.from ((utf8 s).map ofByte) h⟩ else .new _

/-! ## Encodings -/

def nameEnc : Name → Bytes
  | .Anonymous => [0]
  | .Str p s => 1 :: (nameEnc p ++ enc s)
  | .Num p n => 2 :: (nameEnc p ++ enc n)

instance : Codec Name where
  enc := nameEnc
  unamb {a a' r r'} h := by
    induction a generalizing a' r r' with
    | Anonymous => cases a' <;> simp_all [nameEnc]
    | Str p s ih | Num p s ih =>
      cases a' <;> simp only [nameEnc] at h <;> peel
      simp only [iff_of ih, enc_append_eq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; simp

def levelEnc : Level → Bytes
  | .Zero => [0]
  | .Succ l => 1 :: levelEnc l
  | .Max a b => 2 :: (levelEnc a ++ levelEnc b)
  | .IMax a b => 3 :: (levelEnc a ++ levelEnc b)
  | .Param n => 4 :: enc n

instance : Codec Level where
  enc := levelEnc
  unamb {a a' r r'} h := by
    induction a generalizing a' r r' with
    | Zero => cases a' <;> simp_all [levelEnc]
    | Succ l ih =>
      cases a' <;> simp only [levelEnc] at h <;> peel
      obtain ⟨rfl, rfl⟩ := ih h; simp
    | Max a b iha ihb | IMax a b iha ihb =>
      cases a' <;> simp only [levelEnc] at h <;> peel
      simp only [iff_of iha, iff_of ihb] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; simp
    | Param n => cases a' <;> simp only [levelEnc] at h <;> peel; simp_all

instance : Codec BinderInfo where
  enc | .Default => [0] | .Implicit => [1] | .StrictImplicit => [2] | .InstImplicit => [3]
  unamb {a a' r r'} h := by cases a <;> cases a' <;> simp_all

instance : Codec Literal where
  enc | .Nat n => 0 :: enc n | .Str s => 1 :: enc s
  unamb {a a' r r'} h := by cases a <;> cases a' <;> peel <;> simp_all

def exprEnc : Expr → Bytes
  | .BVar i => 0 :: enc i
  | .Sort l => 1 :: enc l
  | .Const n us => 2 :: (enc n ++ enc us)
  | .App f a => 3 :: (exprEnc f ++ exprEnc a)
  | .Lam n t b bi => 4 :: (enc n ++ exprEnc t ++ exprEnc b ++ enc bi)
  | .Forall n t b bi => 5 :: (enc n ++ exprEnc t ++ exprEnc b ++ enc bi)
  | .Let n t v b nd => 6 :: (enc n ++ exprEnc t ++ exprEnc v ++ exprEnc b ++ enc nd)
  | .Lit l => 7 :: enc l
  | .Proj s i e => 8 :: (enc s ++ enc i ++ exprEnc e)

instance : Codec Expr where
  enc := exprEnc
  unamb {a a' r r'} h := by
    induction a generalizing a' r r' with
    | BVar | «Sort» | Const | Lit => cases a' <;> simp only [exprEnc] at h <;> peel; simp_all
    | App f x ihf ihx =>
      cases a' <;> simp only [exprEnc] at h <;> peel
      simp only [iff_of ihf, iff_of ihx] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; simp
    | Lam n t b bi iht ihb | Forall n t b bi iht ihb =>
      cases a' <;> simp only [exprEnc] at h <;> peel
      simp only [iff_of iht, iff_of ihb, enc_append_eq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; simp
    | Let n t v b nd iht ihv ihb =>
      cases a' <;> simp only [exprEnc] at h <;> peel
      simp only [iff_of iht, iff_of ihv, iff_of ihb, enc_append_eq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; simp
    | Proj s i e ih =>
      cases a' <;> simp only [exprEnc] at h <;> peel
      simp only [iff_of ih] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp

instance : Codec ConstVal where
  enc c := enc c.name ++ enc c.lparams ++ enc c.ty
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp

instance : Codec Hints where
  enc | .Opaque => [0] | .Abbrev => [1] | .Regular h => 2 :: enc h
  unamb {a a' r r'} h := by cases a <;> cases a' <;> peel <;> simp_all

instance : Codec Safety where
  enc | .Safe => [0] | .Unsafe => [1] | .Partial => [2]
  unamb {a a' r r'} h := by cases a <;> cases a' <;> simp_all

instance : Codec Ctor where
  enc c := enc c.name ++ enc c.ty
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl⟩ := h; simp

instance : Codec IndType where
  enc t := enc t.name ++ enc t.ty ++ enc t.ctors
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp

instance : Codec StmtKind where
  enc | .Thm => [0] | .Defn => [1] | .Opaque => [2]
  unamb {a a' r r'} h := by cases a <;> cases a' <;> simp_all

def declEnc : Decl → Bytes
  | .Axiom c u => 0 :: (enc c ++ enc u)
  | .Defn c v h s all => 1 :: (enc c ++ enc v ++ enc h ++ enc s ++ enc all)
  | .Thm c v all => 2 :: (enc c ++ enc v ++ enc all)
  | .Opaque c v u all => 3 :: (enc c ++ enc v ++ enc u ++ enc all)
  | .Quot => [4]
  | .Induct ls n ts u => 5 :: (enc ls ++ enc n ++ enc ts ++ enc u)
  | .Stmt k c => 6 :: (enc k ++ enc c)

instance : Codec Decl where
  enc := declEnc
  unamb {a a' r r'} h := by
    cases a <;> cases a' <;> simp only [declEnc] at h <;> peel <;> simp_all

/-! ## Journals -/

instance : Codec margin_core.encode.KernelId where
  enc k := enc k.name ++ enc k.version ++ enc k.source ++ enc k.patches ++ enc k.config
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; simp

/-- A digest, a kernel ID, a module ID and a journal, as in `real.rs`. -/
abbrev D32 := Array Std.U8 32#usize
abbrev KId := margin_core.encode.KernelId
abbrev Mod := alloc.vec.Vec Std.U8
abbrev Jr := margin_core.data.Journal D32 KId Mod

instance : Codec (margin_core.data.Use D32 Mod) where
  enc u := enc u.iface ++ enc u.module ++ enc u.owner
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp

/-- `CE(J)`: the fields in the order of the formats' `Journal`. -/
instance : Codec Jr where
  enc j := magic ++ enc j.self_id ++ enc j.kernels ++ enc j.env ++ enc j.owner ++ enc j.uses ++
    enc j.module ++ enc j.is_public ++ enc j.note ++ enc j.iface ++ enc j.size.val
  unamb {a a' r r'} h := by
    cases a; cases a'
    simp only [magic] at h; peel
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs, rfl⟩ := h
    simp only [margin_core.data.Journal.mk.injEq, true_and, and_true]
    scalar_tac

/-! ## What a declaration says

Each definition is that of `Formats/Draft/CE.lean` with the same name. -/

namespace CE

/-- `header(d)`. -/
def header : Decl → Decl
  | .Thm c _ _ => .Stmt .Thm c
  | .Defn c _ _ .Safe _ => .Stmt .Defn c
  | .Opaque c _ false _ => .Stmt .Opaque c
  | d => d

/-- `entry(d)`. -/
def entry : Decl → Decl
  | .Thm c _ _ => .Stmt .Thm c
  | d => d

def stmtKind : StmtKind → Kind
  | .Thm => .thm | .Defn => .defn | .Opaque => .opaque

def kind : Decl → Kind
  | .Thm .. => .thm
  | .Defn _ _ _ .Safe _ => .defn
  | .Opaque _ _ false _ => .opaque
  | .Stmt k _ => stmtKind k
  | _ => .other

def levels : Decl → List Name
  | .Axiom c _ | .Defn c _ _ _ _ | .Thm c _ _ | .Opaque c _ _ _ | .Stmt _ c => c.lparams.val
  | .Quot => []
  | .Induct ls _ _ _ => ls.val

def type : Decl → Expr
  | .Axiom c _ | .Defn c _ _ _ _ | .Thm c _ _ | .Opaque c _ _ _ | .Stmt _ c => c.ty
  | _ => .Sort .Zero

def isStmt : Decl → Bool
  | .Stmt .. => true
  | _ => false

/-- An axiom or a statement form. -/
def assumed : Decl → Bool
  | .Axiom .. | .Stmt .. => true
  | _ => false

def safe : Decl → Bool
  | .Axiom _ u | .Opaque _ _ u _ | .Induct _ _ _ u => !u
  | .Defn _ _ _ .Safe _ => true
  | .Defn .. => false
  | .Thm .. | .Quot | .Stmt .. => true

/-- The name `n.s`. -/
def dot (n : Name) (s : String) : Name := .Str n (text s)
def top (s : String) : Name := dot .Anonymous s

/-- `names(d)`, for a block that is not nested. -/
def names : Decl → List Name
  | .Axiom c _ | .Defn c _ _ _ _ | .Thm c _ _ | .Opaque c _ _ _ | .Stmt _ c => [c.name]
  | .Quot => [top "Quot", dot (top "Quot") "mk", dot (top "Quot") "lift", dot (top "Quot") "ind"]
  | .Induct _ _ ts _ => ts.val.map (·.name) ++ ts.val.flatMap (·.ctors.val.map (·.name)) ++
      ts.val.map (dot ·.name "rec")

/-- `key(d)`. -/
def key (d : Decl) : Name := (names d).headD .Anonymous

/-- The names an expression mentions. -/
def exprRefs : Expr → List Name
  | .BVar _ | .Sort _ => []
  | .Const n _ => [n]
  | .App f a => exprRefs f ++ exprRefs a
  | .Lam _ t b _ | .Forall _ t b _ => exprRefs t ++ exprRefs b
  | .Let _ t v b _ => exprRefs t ++ exprRefs v ++ exprRefs b
  | .Lit (.Nat _) => [top "Nat"]
  | .Lit (.Str _) => [top "String"]
  | .Proj s _ e => s :: exprRefs e

open Classical in
/-- `refs(d)`. -/
noncomputable def refs : Decl → List Name
  | .Axiom c _ | .Stmt _ c => exprRefs c.ty
  | .Defn c v _ _ _ | .Thm c v _ | .Opaque c v _ _ => exprRefs c.ty ++ exprRefs v
  | .Quot => [top "Eq"]
  | .Induct ls n ts u => (ts.val.flatMap fun t ↦ exprRefs t.ty ++
      t.ctors.val.flatMap (exprRefs ·.ty)).filter (· ∉ names (.Induct ls n ts u))

/-- A value or proof; a block's types and constructor types. -/
def body : Decl → List Expr
  | .Defn _ v _ _ _ | .Thm _ v _ | .Opaque _ v _ _ => [v]
  | .Induct _ _ ts _ => ts.val.flatMap fun t ↦ t.ty :: t.ctors.val.map (·.ty)
  | _ => []

theorem header_eq (d : Decl) (h : kind d ≠ .other) :
    ∃ (k : StmtKind) (c : ConstVal), stmtKind k = kind d ∧ header d = .Stmt k c ∧ c.name = key d ∧
      c.lparams.val = levels d ∧ c.ty = type d := by
  cases d with
  | Defn c v hs s all => cases s <;> simp_all [kind, header, key, names, levels, type, stmtKind]
  | Opaque c v u all => cases u <;> simp_all [kind, header, key, names, levels, type, stmtKind]
  | Thm c v all => exact ⟨.Thm, c, rfl, rfl, rfl, rfl, rfl⟩
  | Stmt k c => exact ⟨k, c, rfl, rfl, rfl, rfl, rfl⟩
  | _ => simp [kind] at h

/-- Split a declaration by its form, its safety and its kind, then compute. -/
macro "by_form" d:ident : tactic => `(tactic| (
  cases $d:ident with
  | Defn _ _ _ s _ => cases s <;> rfl
  | Opaque _ _ u _ => cases u <;> rfl
  | Stmt k _ => cases k <;> rfl
  | _ => rfl))

end CE

noncomputable instance : DeclForm Name Expr Decl where
  key := CE.key
  names := CE.names
  refs := CE.refs
  levels := CE.levels
  type := CE.type
  kind := CE.kind
  body := CE.body
  exprRefs := CE.exprRefs
  header := CE.header
  entry := CE.entry
  isStmt := CE.isStmt
  assumed := CE.assumed
  safe := CE.safe
  key_header d := by by_form d
  key_entry d := by by_form d
  names_header d := by by_form d
  names_entry d := by by_form d
  kind_header d := by by_form d
  kind_entry d := by by_form d
  safe_header d := by by_form d
  entry_thm d := by by_form d
  header_stmt d h := by obtain ⟨k, c, -, hc, -⟩ := CE.header_eq d h; rw [hc]; rfl
  header_other d h := by
    cases d with
    | Defn c v h s all => cases s <;> simp_all [CE.kind, CE.header]
    | Opaque c v u all => cases u <;> simp_all [CE.kind, CE.header]
    | Stmt k c => rfl
    | _ => simp_all [CE.kind, CE.header]
  header_det d d' h hk hl ht hkd := by
    obtain ⟨k, c, hk1, hd, h1, h2, h3⟩ := CE.header_eq d h
    obtain ⟨k', c', hk2, hd', h1', h2', h3'⟩ := CE.header_eq d' (hkd ▸ h)
    have hkk : CE.stmtKind k = CE.stmtKind k' := by rw [hk1, hk2]; exact hkd
    have hk : k = k' := by cases k <;> cases k' <;> simp only [CE.stmtKind, reduceCtorEq] at hkk ⊢
    have hc : c = c' := by
      cases c; cases c'
      simp only [ConstVal.mk.injEq]
      exact ⟨by simp_all, vec_val_inj (by simp_all), by simp_all⟩
    rw [hd, hd', hk, hc]
  stmt_fixed d h := by cases d <;> simp_all [CE.isStmt, CE.header, CE.entry]
  refs_header d := by
    cases d with
    | Defn c v h s all => cases s <;> simp [CE.header, CE.refs]
    | Opaque c v u all => cases u <;> simp [CE.header, CE.refs]
    | Thm c v all => simp [CE.header, CE.refs]
    | _ => exact List.Subset.refl _
  body_stmt d h := by cases d <;> simp_all [CE.isStmt, CE.body]
  thm_any_proof d p h := by
    cases d with
    | Thm c v all => exact ⟨.Thm c p all, rfl, rfl, rfl, rfl, rfl⟩
    | Stmt k c =>
      cases k <;> simp only [CE.kind, CE.stmtKind, reduceCtorEq] at h
      exact ⟨.Thm c p (.new _), rfl, rfl, rfl, rfl, rfl⟩
    | Defn c v hs s all => cases s <;> simp [CE.kind] at h
    | Opaque c v u all => cases u <;> simp [CE.kind] at h
    | _ => simp [CE.kind] at h
  refs_complete d n hn hnot := by
    cases d with
    | Induct ls k ts u =>
      simp only [CE.refs, List.mem_filter, decide_eq_true_eq]
      refine ⟨?_, hnot⟩
      simp only [CE.type, CE.body, List.flatMap_cons, CE.exprRefs, List.nil_append,
        List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_append] at hn ⊢
      obtain ⟨e, ⟨t, ht, he⟩, hne⟩ := hn
      refine ⟨t, ht, ?_⟩
      rcases he with rfl | ⟨c, hc, rfl⟩
      · exact .inl hne
      · exact .inr ⟨c, hc, hne⟩
    | _ => simp_all [CE.refs, CE.type, CE.body, CE.exprRefs]
  assumed_stmt d h := by cases d <;> simp_all [CE.isStmt, CE.assumed]
  assumed_kind d h := by cases d <;> simp_all [CE.isStmt, CE.assumed, CE.kind]
  names_key d := by
    show CE.names d = [] ∨ CE.names d = CE.key d :: _
    unfold CE.key
    cases h : CE.names d with
    | nil => exact .inl rfl
    | cons a t => exact .inr rfl

end MarginCore
