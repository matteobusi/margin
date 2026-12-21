/-
# Formats: hashes, leaves and trees

Every hash input starts with its **domain**, a `str` (so no domain is a prefix of
another's encoding), then the fields. `sha` is SHA-256, a parameter: nothing here assumes
anything about it.

**What CE must satisfy** is all this file assumes of it: encodings of names and
declarations that read back one way, and `key`, `names`, `refs`, `header`, `entry`, with
the laws of `DeclForm`. The bytes of CE are fixed with `margin-core`, as version `ce1` of
the formats: CE bytes that change make a new version, with new domains (`ce2/…`), so that
no hash of one version equals a hash of another unless their inputs collide.

**A5, reduced.** The model assumes (A5) that interface hashes are injective and that
hashes of different kinds never coincide. No function from unbounded bytes to 32 bytes
is injective, so the formats cannot meet A5 as stated; instead each law holds for them
unless two of the inputs of the hashes involved collide (`CollisionIn sha S`, for an
explicit, finite `S`): a SHA-256 collision one could exhibit. So A5 is "the inputs the
protocol hashes do not collide": the encodings add no assumption of their own. The
theorems carry the names of the fields of `HashLaws`, which the model's `HashFn`
extends: `leaf_inj`, `node_inj`, `leaf_ne_node`, `empty_ne_node`, `empty_ne_leaf`.

| Domain | Input after the domain | Spec name |
|---|---|---|
| `ce1/name` | `CE(n)` | `name_hash(n)` |
| `ce1/decl` | `CE(d)` | `decl_hash(d)` |
| `ce1/axioms` | `CE(A)` | `axioms_hash(A)` |
| `ce1/leaf-salt` | salt (32) ‖ `u32 i` | `s_i` |
| `ce1/leaf-order` | salt (32) ‖ `name_hash(key e)`, `e = entry(d)` | the order of private leaves |
| `ce1/leaf/private` | `s_i` ‖ `name_hash(key e)` ‖ `decl_hash(e)` ‖ `axioms_hash(ax d)`, `e = entry(d)` | private leaf |
| `ce1/leaf/public` | `name_hash(key e)` ‖ `decl_hash(e)` ‖ `axioms_hash(ax d)`, `e = entry(d)` | public leaf |
| `ce1/names` | `CE(names(d))` | `names_hash(d)` |
| `ce1/leaf/env-decl` | `name_hash(key d)` ‖ `decl_hash(header d)` ‖ `decl_hash(d)` ‖ `axioms_hash(ax d)` ‖ `names_hash(d)` | declaration-tree leaf |
| `ce1/leaf/env-name` | `name_hash(n)` ‖ `name_hash(key d)` | name-tree leaf |
| `ce1/node` | left (32) ‖ right (32) | interior node |
| `ce1/empty` | nothing | root of no leaves |
| `ce1/env-root` | `decl_root` ‖ `uvar` count ‖ `name_root` ‖ `uvar` count | `env_root` |
| `ce1/journal` | `CE(J)` | `journal_hash(J)` (`Journal.lean`) |
| `ce1/kernel-patches` | `list` of (`str` file name, `list u8` contents) | kernel ID `patches` (`Journal.lean`) |
| `ce1/kernel-config` | `list u8` configuration ‖ `list str` built-in names | kernel ID `config` (`Journal.lean`) |
| `ce1/owner/ml-dsa-87` | public key (2592) | `owner` (`Journal.lean`) |
-/
module

public import MarginModel.Concrete.Formats.Codec
public import MarginModel.Concrete.HashLaws
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace MarginModel.Formats

/-- The kind of a declaration that has a statement form: a theorem, a safe definition or a
safe opaque constant; `other` for any other declaration. A statement form has the kind of
its declaration. -/
inductive Kind where
  | thm | defn | «opaque» | other
  deriving DecidableEq

/-- What the protocol needs of declarations, besides encodings of names `N` and
declarations `D` that read back one way (`Codec N`, `Codec D`); `E` are expressions:

* `names(d)`: the names `d` adds to an environment, in the order Lean's kernel adds them
  (an inductive block: its types, their constructors, their recursors); `key(d)`, the
  first. The guest computes it for what it may get as a module declaration or a
  dependency's entry; for a nested environment block (whose auxiliary recursors depend on
  the kernel's analysis) it takes the list the declaration leaf commits (A6);
* `refs(d)`: the names `d` mentions (`const` names, `proj` structure names, the types of
  literals), in its type, value and proof; for an inductive block, without the names it
  defines (normative: `Draft.Decl.refs`);
* `levels(d)`, `type(d)`: its universe parameters and type; `kind(d)`;
* `body(d)`: its other expressions (a value or proof; a block's constructor types);
  `exprRefs(e)`: the names expression `e` mentions;
* `header(d)`: the statement form of a theorem, safe definition or safe opaque constant;
  anything else itself;
* `entry(d)`: what a leaf shows, a theorem's header and anything else itself;
* `isStmt d`: whether `d` is a statement form;
* `assumed d`: whether a kernel takes `d` without checking it: an axiom or a statement
  form (the guest refuses these in modules, `userKinds`, and counts them in `ax(d)`).
  Normative as the draft's `Decl.assumed` (the laws alone would let an axiom be
  unassumed);
* `safe d`: whether `d` is safe: a definition whose safety is `safe`, or any other
  declaration not marked `unsafe`. Normative as the draft's `Decl.safe`.

The laws: `header` and `entry` keep the key, the names and the kind, and `header` whether `d` is safe; **a statement form is
determined by the key, universe parameters, type and kind** (`header_det`), has no body,
and a theorem's type does not depend on its proof (`thm_any_proof`): so no statement form
holds a proof (`header_proof_free`); it is its own header and entry, and is never a full
declaration; `header(d)` mentions no more than `d`; `refs(d)` misses no name its
expressions mention (`refs_complete`). What `exprRefs` and `refs` return is fixed for
every CE: `Expr.refs` and `Decl.refs` of `Draft/CE.lean` (every constant, the structure
of every projection, the type of every literal), which are normative although the draft's
bytes are not. The laws alone would allow `refs` always empty. So are `assumed`, as the
draft's `Decl.assumed`, and `names` for non-nested declarations, as `Decl.names` (the
laws would allow leaving out a recursor, which `fresh` would then not check). `Draft/CE.lean` is one CE
that satisfies all this. -/
class DeclForm (N E : outParam Type) (D : Type) where
  key : D → N
  names : D → List N
  refs : D → List N
  levels : D → List N
  type : D → E
  kind : D → Kind
  body : D → List E
  exprRefs : E → List N
  header : D → D
  entry : D → D
  isStmt : D → Bool
  assumed : D → Bool
  safe : D → Bool
  key_header : ∀ d, key (header d) = key d
  key_entry : ∀ d, key (entry d) = key d
  names_header : ∀ d, names (header d) = names d
  names_entry : ∀ d, names (entry d) = names d
  kind_header : ∀ d, kind (header d) = kind d
  kind_entry : ∀ d, kind (entry d) = kind d
  header_stmt : ∀ d, kind d ≠ .other → isStmt (header d) = true
  header_other : ∀ d, kind d = .other → header d = d
  header_det : ∀ d d', kind d ≠ .other → key d = key d' → levels d = levels d' →
    type d = type d' → kind d = kind d' → header d = header d'
  stmt_fixed : ∀ d, isStmt d = true → header d = d ∧ entry d = d
  refs_header : ∀ d, refs (header d) ⊆ refs d
  entry_thm : ∀ d, entry d = if kind d = .thm then header d else d
  body_stmt : ∀ d, isStmt d = true → body d = []
  thm_any_proof : ∀ d (p : E), kind d = .thm → ∃ d', kind d' = .thm ∧ key d' = key d ∧
    levels d' = levels d ∧ type d' = type d ∧ body d' = [p]
  refs_complete : ∀ d, ∀ n ∈ (type d :: body d).flatMap exprRefs, n ∉ names d → n ∈ refs d
  assumed_stmt : ∀ d, isStmt d = true → assumed d = true
  assumed_kind : ∀ d, assumed d = true → kind d = .other ∨ isStmt d = true
  safe_header : ∀ d, safe (header d) = safe d
  names_key : ∀ d, names d = [] ∨ names d = key d :: (names d).tail

/-- A theorem's statement form is the same whatever its proof: it holds none. -/
theorem DeclForm.header_proof_free {N E D : Type} [DeclForm N E D] (d : D) (p : E)
    (h : kind d = .thm) : ∃ d', body d' = [p] ∧ header d' = header d := by
  obtain ⟨d', hk, hkey, hl, ht, hb⟩ := thm_any_proof d p h
  exact ⟨d', hb, header_det d' d (by simp [hk]) hkey hl ht (hk.trans h.symm)⟩

export DeclForm (key header entry)

variable (sha : Bytes → Digest)

/-- **A theorem's entry, and so its leaf, holds no proof**: two theorems with the same
key, universe parameters and type have the same entry, whatever their proofs. -/
theorem DeclForm.entry_proof_free {N E D : Type} [DeclForm N E D] {d d' : D}
    (h : kind d = .thm) (hk : key d = key d') (hl : levels d = levels d')
    (ht : type d = type d') (hk' : kind d = kind d') : entry d = entry d' := by
  rw [entry_thm, entry_thm, ite_eq_left h, ite_eq_left (hk' ▸ h)]
  exact header_det d d' (by rw [h]; decide) hk hl ht hk'

/-- The bytes hashed for domain `dom` and fields `body`. -/
def hashIn (dom : String) (body : Bytes) : Bytes := enc dom ++ body

/-- A hash with its domain. -/
def hashOf (dom : String) (body : Bytes) : Digest := sha (hashIn dom body)

/-- **A collision among the inputs `S`**: two different inputs in `S` with the same
digest. Each theorem below that can fail by a collision names its `S`, the finitely many
inputs its values were hashed from, so the failure is a SHA-256 collision one could
exhibit. (Some collision always exists, by pigeonhole: no theorem concludes only that.)
-/
def CollisionIn (S : Set Bytes) : Prop := ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ sha x = sha y

variable {sha}

theorem CollisionIn.mono {S T : Set Bytes} (h : S ⊆ T) : CollisionIn sha S → CollisionIn sha T
  | ⟨x, hx, y, hy, hc⟩ => ⟨x, h hx, y, h hy, hc⟩

/-- A collision between `x` and `y` is one among any inputs that hold both. -/
theorem CollisionIn.of_pair {x y : Bytes} {T : Set Bytes} (hx : x ∈ T) (hy : y ∈ T)
    (h : CollisionIn sha {x, y}) : CollisionIn sha T :=
  h.mono (Set.insert_subset_iff.2 ⟨hx, Set.singleton_subset_iff.2 hy⟩)

/-- Equal hashes: same domain and same input, or a collision between the two inputs. -/
theorem hashOf_eq {d d' : String} {b b' : Bytes} (h : hashOf sha d b = hashOf sha d' b') :
    (d = d' ∧ b = b') ∨ CollisionIn sha {hashIn d b, hashIn d' b'} := by
  by_cases hx : hashIn d b = hashIn d' b'
  · exact .inl (enc_append_eq.mp hx)
  · exact .inr ⟨_, .inl rfl, _, .inr rfl, hx, h⟩

/-- Hashes of different domains are equal only by a collision. -/
theorem hashOf_dom {d d' : String} {b b' : Bytes} (hd : d ≠ d')
    (h : hashOf sha d b = hashOf sha d' b') : CollisionIn sha {hashIn d b, hashIn d' b'} :=
  (hashOf_eq h).resolve_left fun h ↦ hd h.1

/-- An injective encoding, hashed in a domain, is injective up to a collision. -/
theorem hashOf_enc_inj {α} [Codec α] {d : String} {a a' : α}
    (h : hashOf sha d (enc a) = hashOf sha d (enc a')) :
    a = a' ∨ CollisionIn sha {hashIn d (enc a), hashIn d (enc a')} :=
  (hashOf_eq h).imp (fun h ↦ Codec.inj h.2) id

variable (sha) {N E D : Type} [Codec N] [Codec D] [DeclForm N E D]

/-! ## Names, declarations, axiom sets -/

def nameHash (n : N) : Digest := hashOf sha "ce1/name" (enc n)
def declHash (d : D) : Digest := hashOf sha "ce1/decl" (enc d)
def axiomsHash (A : List N) : Digest := hashOf sha "ce1/axioms" (enc A)
/-- The hash of the names a declaration defines, as Lean's kernel added them at export
(for a nested block, with its auxiliary recursors, which the guest does not compute). -/
def namesHash (ns : List N) : Digest := hashOf sha "ce1/names" (enc ns)

/-! ## Interface leaves -/

/-- `s_i`: the salt of leaf `i` of a private interface whose run has salt `salt`. -/
def leafSalt (salt : Digest) (i : UInt32) : Digest :=
  hashOf sha "ce1/leaf-salt" (enc salt ++ enc i)

/-- What the leaves of a private interface are sorted by, for the leaf of name hash `h` in
a run with salt `salt`: so that a leaf's place shows nothing of its name. (Public leaves
are sorted by `h`.) -/
def leafOrder (salt h : Digest) : Digest :=
  hashOf sha "ce1/leaf-order" (enc salt ++ enc h)

/-- A private leaf: its salt `s_i`, `entry(d)` and `ax(d)`. It commits to a theorem's
statement, never to its proof. -/
structure PrivLeaf (N D : Type) where
  salt : Digest
  entry : D
  axioms : List N

/-- A public leaf: `entry(d)` and `ax(d)`. The verifier is given the published leaves as
`CE(list PubLeaf)`, sorted by name hash. -/
structure PubLeaf (N D : Type) where
  entry : D
  axioms : List N

instance {N D : Type} [Codec N] [Codec D] : Codec (PubLeaf N D) where
  enc l := enc l.entry ++ enc l.axioms
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl⟩ := h; simp

/-- A canonical public leaf: `ax(d)` strictly sorted by `CE(n)`. -/
def PubLeaf.Canonical {N D : Type} [Codec N] (l : PubLeaf N D) : Prop :=
  StrictlySorted enc l.axioms

/-- A leaf of an interface tree (the model's `Leaf`). -/
inductive Leaf (N D : Type) where
  | priv : PrivLeaf N D → Leaf N D
  | pub : PubLeaf N D → Leaf N D

def leafHash : Leaf N D → Digest
  | .priv l => hashOf sha "ce1/leaf/private" (enc l.salt ++ enc (nameHash sha (key l.entry)) ++
      enc (declHash sha l.entry) ++ enc (axiomsHash sha l.axioms))
  | .pub l => hashOf sha "ce1/leaf/public" (enc (nameHash sha (key l.entry)) ++
      enc (declHash sha l.entry) ++ enc (axiomsHash sha l.axioms))

/-- The inputs of a declaration's name, declaration and axiom-set hashes. -/
def declInputs (k : N) (d : D) (A : List N) : Set Bytes :=
  {hashIn "ce1/name" (enc k), hashIn "ce1/decl" (enc d), hashIn "ce1/axioms" (enc A)}

/-- The inputs a leaf's hash is computed from: its own, and those of its parts. -/
def Leaf.inputs : Leaf N D → Set Bytes
  | .priv l => insert (hashIn "ce1/leaf/private" (enc l.salt ++ enc (nameHash sha (key l.entry)) ++
      enc (declHash sha l.entry) ++ enc (axiomsHash sha l.axioms))) (declInputs (key l.entry) l.entry l.axioms)
  | .pub l => insert (hashIn "ce1/leaf/public" (enc (nameHash sha (key l.entry)) ++
      enc (declHash sha l.entry) ++ enc (axiomsHash sha l.axioms))) (declInputs (key l.entry) l.entry l.axioms)

/-! ## Trees -/

def node (a b : Digest) : Digest := hashOf sha "ce1/node" (enc a ++ enc b)
def empty : Digest := hashOf sha "ce1/empty" []
/-- The input of `node a b`. -/
def nodeIn (a b : Digest) : Bytes := hashIn "ce1/node" (enc a ++ enc b)

/-- Where RFC 9162 splits `n ≥ 2` leaves: the largest power of two below `n`. -/
def split (n : ℕ) : ℕ := 2 ^ Nat.log 2 (n - 1)

theorem split_pos (n : ℕ) : 0 < split n := Nat.two_pow_pos _

theorem split_lt {n : ℕ} (h : 2 ≤ n) : split n < n := by
  have := Nat.pow_log_le_self 2 (x := n - 1) (by omega)
  unfold split; omega

/-- The root of a tree over leaf hashes, shaped as in RFC 9162 (§2.1.1), with Margin's
domains: no leaves give `empty`, one leaf its hash, more the node of the two halves. -/
def root (l : List Digest) : Digest :=
  if _ : l.length ≤ 1 then l.head?.getD (empty sha)
  else node sha (root (l.take (split l.length))) (root (l.drop (split l.length)))
termination_by l.length
decreasing_by
  all_goals
    have h1 := split_pos l.length
    have h2 := split_lt (n := l.length) (by omega)
    simp only [List.length_take, List.length_drop]
    omega

/-- The inputs `root l` hashes: the empty tree's, or each node's. -/
def treeInputs (l : List Digest) : Set Bytes :=
  if _ : l.length ≤ 1 then (if l = [] then {hashIn "ce1/empty" []} else ∅)
  else insert (nodeIn (root sha (l.take (split l.length))) (root sha (l.drop (split l.length))))
    (treeInputs (l.take (split l.length)) ∪ treeInputs (l.drop (split l.length)))
termination_by l.length
decreasing_by
  all_goals
    have h1 := split_pos l.length
    have h2 := split_lt (n := l.length) (by omega)
    simp only [List.length_take, List.length_drop]
    omega

/-! ## Environment root -/

def envDeclLeaf (d : D) (A : List N) : Digest :=
  hashOf sha "ce1/leaf/env-decl" (enc (nameHash sha (key d)) ++ enc (declHash sha (header d)) ++
    enc (declHash sha d) ++ enc (axiomsHash sha A) ++ enc (namesHash sha (DeclForm.names d)))

/-- The inputs of `d`'s declaration-tree leaf, and of its parts. -/
def envDeclInputs (d : D) (A : List N) : Set Bytes :=
  {hashIn "ce1/leaf/env-decl" (enc (nameHash sha (key d)) ++ enc (declHash sha (header d)) ++
    enc (declHash sha d) ++ enc (axiomsHash sha A) ++ enc (namesHash sha (DeclForm.names d))),
   hashIn "ce1/name" (enc (key d)), hashIn "ce1/decl" (enc (header d)),
   hashIn "ce1/decl" (enc d), hashIn "ce1/axioms" (enc A),
   hashIn "ce1/names" (enc (DeclForm.names d))}

/-- A name-tree leaf, from its name hash and the hash of its declaration's key. -/
def nameLeafHash (x : Digest × Digest) : Digest :=
  hashOf sha "ce1/leaf/env-name" (enc x.1 ++ enc x.2)

def envNameLeaf (n k : N) : Digest := nameLeafHash sha (nameHash sha n, nameHash sha k)

/-- `env_root`: the roots of the two trees, each with its number of leaves (so that audit
paths, which depend on the size, are checked against the committed size). -/
def envRoot (declRoot : Digest) (declCount : ℕ) (nameRoot : Digest) (nameCount : ℕ) : Digest :=
  hashOf sha "ce1/env-root" (enc declRoot ++ enc declCount ++ enc nameRoot ++ enc nameCount)

/-! ## Audit paths and absence proofs -/

/-- An audit path (RFC 9162 §2.1.3.1): the leaf's index, the tree's size, and the sibling
hashes from the leaf up. The size must be the committed one (`iface_size`, or a count in
`env_root`). -/
structure AuditPath where
  index : ℕ
  size : ℕ
  siblings : List Digest

instance : Codec AuditPath where
  enc p := enc p.index ++ enc p.size ++ enc p.siblings
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp

/-- RFC 9162 §2.1.3.2, step "while `LSB(fn)` is not set and `fn` is not 0": shift both. -/
def shiftZeros : ℕ → ℕ → ℕ × ℕ
  | 0, sn => (0, sn)
  | fn + 1, sn => if (fn + 1) % 2 = 1 then (fn + 1, sn) else shiftZeros ((fn + 1) / 2) (sn / 2)
termination_by fn => fn
decreasing_by omega

/-- RFC 9162 §2.1.3.2 with Margin's node hash: the root an audit path gives for leaf hash
`r` at index `fn` of a tree whose last index is `sn`, or `none` if the path has the wrong
length. -/
def climbFrom : ℕ → ℕ → Digest → List Digest → Option Digest
  | _, sn, r, [] => if sn = 0 then some r else none
  | fn, sn, r, p :: ps =>
    if sn = 0 then none
    else if fn % 2 = 1 ∨ fn = sn then
      let (fn', sn') := shiftZeros fn sn
      climbFrom (fn' / 2) (sn' / 2) (node sha p r) ps
    else climbFrom (fn / 2) (sn / 2) (node sha r p) ps

/-- An audit path proves leaf hash `h` at its index, in a tree of root `rt` and size `n`. -/
def AuditPath.verifies (p : AuditPath) (rt : Digest) (n : ℕ) (h : Digest) : Prop :=
  p.size = n ∧ p.index < n ∧ climbFrom sha p.index (n - 1) h p.siblings = some rt

/-- Digests compared as 256-bit big-endian numbers: byte by byte. -/
def Digest.lt (a b : Digest) : Prop := List.Lex (· < ·) a.1 b.1

/-- A leaf of the name tree, as an absence proof shows it: its name hash, the hash of the
key of the declaration that defines the name, and its audit path. -/
structure NameLeaf where
  nameHash : Digest
  keyHash : Digest
  path : AuditPath

instance : Codec NameLeaf where
  enc l := enc l.nameHash ++ enc l.keyHash ++ enc l.path
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp

/-- **An absence proof** of a name whose hash is `h`, against a name tree of root `rt` and
size `n`: the adjacent leaves around `h`, or the first leaf alone if `h` is below it, the
last alone if `h` is above it, or nothing if the tree is empty. -/
def Absent (rt : Digest) (n : ℕ) (h : Digest) (lo hi : Option NameLeaf) : Prop :=
  let ok (l : NameLeaf) := l.path.verifies sha rt n (nameLeafHash sha (l.nameHash, l.keyHash))
  match lo, hi with
  | some a, some b => ok a ∧ ok b ∧ b.path.index = a.path.index + 1 ∧
      Digest.lt a.nameHash h ∧ Digest.lt h b.nameHash
  | none, some b => ok b ∧ b.path.index = 0 ∧ Digest.lt h b.nameHash
  | some a, none => ok a ∧ a.path.index + 1 = n ∧ Digest.lt a.nameHash h
  | none, none => n = 0 ∧ rt = empty sha

/-! ## What travels in a run's private input -/

/-- A dependency opening, for one dependency it is opened from: `entry(d)`, `ax(d)`, the
leaf's salt and its audit path in that dependency's interface. Openings travel between
owners: this is their format. -/
structure DepOpening (N D : Type) where
  entry : D
  axioms : List N
  salt : Digest
  path : AuditPath

instance : Codec (DepOpening N D) where
  enc o := enc o.entry ++ enc o.axioms ++ enc o.salt ++ enc o.path
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; simp

/-- An environment opening, with `ax(d)`, `names(d)` and its audit path in the declaration
tree: `d` in full, or (statement-only) the bytes `h` of `header(d)` with `decl_hash(d)`.
The kernels are given `d`, or `h` (`given`), never anything else; the guest takes the
names from the opening, which the leaf commits. -/
inductive EnvOpening (N D : Type) where
  | full (decl : D) (axioms : List N) (names : List N) (path : AuditPath)
  | stmt (header : D) (declHash : Digest) (axioms : List N) (names : List N) (path : AuditPath)

def EnvOpening.encode : EnvOpening N D → Bytes
  | .full d A ns p => 0 :: (Codec.enc d ++ Codec.enc A ++ Codec.enc ns ++ Codec.enc p)
  | .stmt h x A ns p =>
    1 :: (Codec.enc h ++ Codec.enc x ++ Codec.enc A ++ Codec.enc ns ++ Codec.enc p)

instance : Codec (EnvOpening N D) where
  enc := EnvOpening.encode
  unamb {a a' r r'} h := by
    cases a <;> cases a' <;> simp only [EnvOpening.encode] at h <;> peel <;> simp_all

/-- What the kernels are given. -/
def EnvOpening.given : EnvOpening N D → D
  | .full d _ _ _ | .stmt d _ _ _ _ => d

def EnvOpening.axioms : EnvOpening N D → List N
  | .full _ A _ _ | .stmt _ _ A _ _ => A

def EnvOpening.path : EnvOpening N D → AuditPath
  | .full _ _ _ p | .stmt _ _ _ _ p => p

/-- The names the opening claims the declaration defines. -/
def EnvOpening.names : EnvOpening N D → List N
  | .full _ _ ns _ | .stmt _ _ _ ns _ => ns

/-- The declaration-tree leaf an opening claims: for a statement-only one, from `h`'s hash
and the given `decl_hash(d)`. -/
def EnvOpening.leaf : EnvOpening N D → Digest
  | .full d A ns _ => hashOf sha "ce1/leaf/env-decl" (enc (nameHash sha (key d)) ++
      enc (declHash sha (header d)) ++ enc (declHash sha d) ++ enc (axiomsHash sha A) ++
      enc (namesHash sha ns))
  | .stmt h x A ns _ => hashOf sha "ce1/leaf/env-decl" (enc (nameHash sha (key h)) ++
      enc (declHash sha h) ++ enc x ++ enc (axiomsHash sha A) ++ enc (namesHash sha ns))

/-- The inputs the leaf an opening claims is computed from (for a statement-only one, not
`decl_hash(d)`, which is given). -/
def EnvOpening.inputs : EnvOpening N D → Set Bytes
  | .full d A ns _ => {hashIn "ce1/leaf/env-decl" (enc (nameHash sha (key d)) ++
      enc (declHash sha (header d)) ++ enc (declHash sha d) ++ enc (axiomsHash sha A) ++
      enc (namesHash sha ns)), hashIn "ce1/name" (enc (key d)),
      hashIn "ce1/decl" (enc (header d)), hashIn "ce1/decl" (enc d),
      hashIn "ce1/axioms" (enc A), hashIn "ce1/names" (enc ns)}
  | .stmt h x A ns _ => {hashIn "ce1/leaf/env-decl" (enc (nameHash sha (key h)) ++
      enc (declHash sha h) ++ enc x ++ enc (axiomsHash sha A) ++ enc (namesHash sha ns)),
      hashIn "ce1/name" (enc (key h)), hashIn "ce1/decl" (enc h),
      hashIn "ce1/axioms" (enc A), hashIn "ce1/names" (enc ns)}

/-! ## A5, reduced to collisions among named inputs

The model's `HashLaws` (A5) asks for injectivity on all inputs, which no function from
unbounded bytes to 32 bytes has. Instead, each law is proved for the formats up to a
collision among the inputs of the hashes involved: A5 is "nobody finds a SHA-256
collision", read as "the inputs the protocol hashes do not collide". -/

variable {sha}

/-- Membership in the input sets: the unfoldings `simp` needs. -/
macro "inputs" : tactic => `(tactic| simp [Leaf.inputs, declInputs, EnvOpening.inputs,
  envDeclInputs, nodeIn])

theorem leaf_inj {l l' : Leaf N D} (h : leafHash sha l = leafHash sha l') :
    l = l' ∨ CollisionIn sha (l.inputs sha ∪ l'.inputs sha) := by
  cases l with
  | priv a =>
    cases l' with
    | pub b => exact .inr ((hashOf_dom (by decide) h).of_pair (by inputs) (by inputs))
    | priv b =>
      rcases hashOf_eq h with ⟨-, hb⟩ | hc
      · simp only [List.append_assoc, enc_append_eq, enc_eq] at hb
        obtain ⟨hs, -, hd, hA⟩ := hb
        rcases hashOf_enc_inj hd with hd | hc
        · rcases hashOf_enc_inj hA with hA | hc
          · cases a; cases b; simp_all
          · exact .inr (hc.of_pair (by inputs) (by inputs))
        · exact .inr (hc.of_pair (by inputs) (by inputs))
      · exact .inr (hc.of_pair (by inputs) (by inputs))
  | pub a =>
    cases l' with
    | priv b => exact .inr ((hashOf_dom (by decide) h).of_pair (by inputs) (by inputs))
    | pub b =>
      rcases hashOf_eq h with ⟨-, hb⟩ | hc
      · simp only [List.append_assoc, enc_append_eq, enc_eq] at hb
        obtain ⟨-, hd, hA⟩ := hb
        rcases hashOf_enc_inj hd with hd | hc
        · rcases hashOf_enc_inj hA with hA | hc
          · cases a; cases b; simp_all
          · exact .inr (hc.of_pair (by inputs) (by inputs))
        · exact .inr (hc.of_pair (by inputs) (by inputs))
      · exact .inr (hc.of_pair (by inputs) (by inputs))

theorem node_inj {a b c d : Digest} (h : node sha a b = node sha c d) :
    (a = c ∧ b = d) ∨ CollisionIn sha {nodeIn a b, nodeIn c d} :=
  (hashOf_eq h).imp (fun ⟨_, h⟩ ↦ by simpa using h) id

theorem leaf_ne_node (l : Leaf N D) (a b : Digest) (h : leafHash sha l = node sha a b) :
    CollisionIn sha (insert (nodeIn a b) (l.inputs sha)) := by
  cases l <;> exact (hashOf_dom (by decide) h).of_pair (by inputs) (by inputs)

theorem empty_ne_node (a b : Digest) (h : empty sha = node sha a b) :
    CollisionIn sha {hashIn "ce1/empty" [], nodeIn a b} :=
  hashOf_dom (by decide) h

theorem empty_ne_leaf (l : Leaf N D) (h : empty sha = leafHash sha l) :
    CollisionIn sha (insert (hashIn "ce1/empty" []) (l.inputs sha)) := by
  cases l <;> exact (hashOf_dom (by decide) h).of_pair (by inputs) (by inputs)

/-- **Environment openings are faithful:** an opening whose leaf is the environment's
leaf for `d` gives the kernels `d` or `header(d)`, with `ax(d)` and `names(d)`, unless the
inputs of the two leaves collide. (The path proves the leaf is the environment's:
`AuditPath.verifies_sound`.) -/
theorem envOpening_sound {o : EnvOpening N D} {d : D} {A : List N}
    (h : o.leaf sha = envDeclLeaf sha d A) :
    ((o.given = d ∨ o.given = header d) ∧ o.axioms = A ∧ o.names = DeclForm.names d) ∨
      CollisionIn sha (o.inputs sha ∪ envDeclInputs sha d A) := by
  cases o with
  | full d' A' ns p =>
    rcases hashOf_eq h with ⟨-, hb⟩ | hc
    · simp only [List.append_assoc, enc_append_eq, enc_eq] at hb
      obtain ⟨-, -, hd, hA, hn⟩ := hb
      rcases hashOf_enc_inj hd with rfl | hc
      · rcases hashOf_enc_inj hA with rfl | hc
        · rcases hashOf_enc_inj hn with hn | hc
          · exact .inl ⟨.inl rfl, rfl, hn⟩
          · exact .inr (hc.of_pair (by inputs) (by inputs))
        · exact .inr (hc.of_pair (by inputs) (by inputs))
      · exact .inr (hc.of_pair (by inputs) (by inputs))
    · exact .inr (hc.of_pair (by inputs) (by inputs))
  | stmt h' x A' ns p =>
    rcases hashOf_eq h with ⟨-, hb⟩ | hc
    · simp only [List.append_assoc, enc_append_eq, enc_eq] at hb
      obtain ⟨-, hd, -, hA, hn⟩ := hb
      rcases hashOf_enc_inj hd with hd | hc
      · rcases hashOf_enc_inj hA with rfl | hc
        · rcases hashOf_enc_inj hn with hn | hc
          · exact .inl ⟨.inr hd, rfl, hn⟩
          · exact .inr (hc.of_pair (by inputs) (by inputs))
        · exact .inr (hc.of_pair (by inputs) (by inputs))
      · exact .inr (hc.of_pair (by inputs) (by inputs))
    · exact .inr (hc.of_pair (by inputs) (by inputs))

theorem treeInputs_node {l : List Digest} (h : ¬ l.length ≤ 1) : treeInputs sha l =
    insert (nodeIn (root sha (l.take (split l.length))) (root sha (l.drop (split l.length))))
      (treeInputs sha (l.take (split l.length)) ∪ treeInputs sha (l.drop (split l.length))) := by
  rw [treeInputs]; simp [h]

/-- **Roots are injective for a fixed count:** two lists of leaf hashes of the same length
with the same root are equal, unless the inputs of the two trees collide. (The verifier's
`allLeaves` recomputes the root over `iface_size` leaves; this is what makes them the
committed ones.) -/
theorem root_inj : ∀ (l l' : List Digest), l.length = l'.length → root sha l = root sha l' →
    l = l' ∨ CollisionIn sha (treeInputs sha l ∪ treeInputs sha l')
  | l, l', hlen, h => by
    by_cases h1 : l.length ≤ 1
    · have h1' : l'.length ≤ 1 := hlen ▸ h1
      rw [root.eq_1 sha l, root.eq_1 sha l'] at h
      simp only [h1, h1', ↓reduceDIte] at h
      match l, l', hlen with
      | [], [], _ => exact .inl rfl
      | [a], [b], _ => simp only [List.head?_cons, Option.getD_some] at h; exact .inl (by rw [h])
      | [], _ :: _, hl | _ :: _, [], hl => simp at hl
      | _ :: _ :: _, _, _ => simp at h1
    · have h1' : ¬ l'.length ≤ 1 := hlen ▸ h1
      have eT := treeInputs_node (sha := sha) h1
      have eT' := treeInputs_node (sha := sha) h1'
      rw [root.eq_1 sha l, root.eq_1 sha l'] at h
      simp only [h1, h1', ↓reduceDIte] at h
      rcases node_inj h with ⟨ha, hb⟩ | hc
      · rw [hlen] at ha hb eT
        have hs := split_lt (n := l'.length) (by omega)
        rcases root_inj (l.take (split l'.length)) (l'.take (split l'.length))
          (by simp [hlen]) ha with ht | hc
        · rcases root_inj (l.drop (split l'.length)) (l'.drop (split l'.length))
            (by simp [hlen]) hb with hd | hc
          · exact .inl (by
              rw [← List.take_append_drop (split l'.length) l, ht, hd, List.take_append_drop])
          · refine .inr (hc.mono ?_)
            rw [eT, eT']; intro z hz; simp only [Set.mem_union, Set.mem_insert_iff] at hz ⊢; tauto
        · refine .inr (hc.mono ?_)
          rw [eT, eT']; intro z hz; simp only [Set.mem_union, Set.mem_insert_iff] at hz ⊢; tauto
      · refine .inr (hc.of_pair ?_ ?_)
        · rw [eT]; exact .inl (.inl rfl)
        · rw [eT']; exact .inr (.inl rfl)
termination_by l => l.length
decreasing_by
  all_goals
    have := split_pos l'.length
    simp only [List.length_take, List.length_drop]
    omega

end MarginModel.Formats
