/-
# Formats: hashes, leaves and trees

Every hash input starts with its **domain**, a `str` (so no domain is a prefix of
another's encoding), then the fields. `sha` is SHA-256, a parameter: nothing here assumes
anything about it.

**What CE must satisfy** is all this file assumes of it: encodings of names and
declarations that read back one way, and `key`, `header`, `entry` (`DeclForm`). The bytes
of CE are fixed with `margin-core`.

**A2, reduced.** The model assumes (A2) that interface hashes are injective and that
hashes of different kinds never coincide. For these formats, each such equation either
holds or gives two different byte strings with the same SHA-256 digest
(`Collision sha`). So A2 is exactly "nobody finds a SHA-256 collision": the encodings add
no assumption of their own. The theorems below carry the names of the fields of the
model's `HashFn`: `leaf_inj`, `node_inj`, `leaf_ne_node`, `empty_ne_node`,
`empty_ne_leaf`.

| Domain | Input after the domain | Spec name |
|---|---|---|
| `ce1/name` | `CE(n)` | `name_hash(n)` |
| `ce1/decl` | `CE(d)` | `decl_hash(d)` |
| `ce1/axioms` | `CE(A)` | `axioms_hash(A)` |
| `ce1/leaf-salt` | salt (32) ‖ `u32 i` | `s_i` |
| `ce1/leaf/private` | `s_i` ‖ `name_hash(key d)` ‖ `decl_hash(header d)` ‖ `decl_hash(d)` ‖ `axioms_hash(ax d)` | private leaf |
| `ce1/leaf/public` | `name_hash(key e)` ‖ `decl_hash(e)` ‖ `axioms_hash(ax d)` ‖ `u32 origin`, `e = entry(d)` | public leaf |
| `ce1/leaf/env-decl` | `name_hash(key d)` ‖ `decl_hash(header d)` ‖ `decl_hash(d)` ‖ `axioms_hash(ax d)` | declaration-tree leaf |
| `ce1/leaf/env-name` | `name_hash(n)` ‖ `name_hash(key d)` | name-tree leaf |
| `ce1/node` | left (32) ‖ right (32) | interior node |
| `ce1/empty` | nothing | root of no leaves |
| `ce1/env-root` | `decl_root` ‖ `name_root` | `env_root` |
| `ce1/journal` | `CE(J)` | `journal_hash(J)` (`Journal.lean`) |
| `ce1/owner/ml-dsa-87` | public key (2592) | `owner` (`Journal.lean`) |
-/
import MarginModel.Formats.Codec
import Mathlib.Data.Nat.Log

namespace MarginModel.Formats

/-- What the protocol needs of declarations, besides encodings of names `N` and
declarations `D` that read back one way (`Codec N`, `Codec D`): `key(d)`, the first name
`d` defines; `header(d)`, its statement form (a theorem, safe definition or safe opaque
constant without its value; anything else itself); `entry(d)`, what a public leaf shows
(a theorem's header; anything else itself). CE itself is fixed with `margin-core`;
`Draft/CE.lean` is one that satisfies this. -/
class DeclForm (N : outParam Type) (D : Type) where
  key : D → N
  header : D → D
  entry : D → D

export DeclForm (key header entry)

variable (sha : Bytes → Digest)

/-- Two different byte strings with the same digest. -/
def Collision : Prop := ∃ x y : Bytes, x ≠ y ∧ sha x = sha y

/-- A hash with its domain. -/
def hashOf (dom : String) (body : Bytes) : Digest := sha (enc dom ++ body)

variable {sha}

/-- Equal hashes: same domain and same input, or a collision. -/
theorem hashOf_eq {d d' : String} {b b' : Bytes} (h : hashOf sha d b = hashOf sha d' b') :
    (d = d' ∧ b = b') ∨ Collision sha := by
  by_cases hx : enc d ++ b = enc d' ++ b'
  · exact .inl (enc_append_eq.mp hx)
  · exact .inr ⟨_, _, hx, h⟩

/-- Hashes of different domains are equal only by a collision. -/
theorem hashOf_dom {d d' : String} {b b' : Bytes} (hd : d ≠ d')
    (h : hashOf sha d b = hashOf sha d' b') : Collision sha :=
  (hashOf_eq h).resolve_left fun h ↦ hd h.1

/-- An injective encoding, hashed in a domain, is injective up to a collision. -/
theorem hashOf_enc_inj {α} [Codec α] {d : String} {a a' : α}
    (h : hashOf sha d (enc a) = hashOf sha d (enc a')) : a = a' ∨ Collision sha :=
  (hashOf_eq h).imp (fun h ↦ Codec.inj h.2) id

variable (sha) {N D : Type} [Codec N] [Codec D] [DeclForm N D]

/-! ## Names, declarations, axiom sets -/

def nameHash (n : N) : Digest := hashOf sha "ce1/name" (enc n)
def declHash (d : D) : Digest := hashOf sha "ce1/decl" (enc d)
def axiomsHash (A : List N) : Digest := hashOf sha "ce1/axioms" (enc A)

/-! ## Interface leaves -/

/-- `s_i`: the salt of leaf `i` of a private interface whose run has salt `salt`. -/
def leafSalt (salt : Digest) (i : UInt32) : Digest :=
  hashOf sha "ce1/leaf-salt" (enc salt ++ enc i)

/-- A private leaf: its salt `s_i`, the declaration, and `ax(d)`. -/
structure PrivLeaf (N D : Type) where
  salt : Digest
  decl : D
  axioms : List N

/-- A public leaf: `entry(d)`, `ax(d)`, and its origin. -/
structure PubLeaf (N D : Type) where
  entry : D
  axioms : List N
  origin : UInt32

/-- A leaf of an interface tree (the model's `Leaf`). -/
inductive Leaf (N D : Type) where
  | priv : PrivLeaf N D → Leaf N D
  | pub : PubLeaf N D → Leaf N D

def leafHash : Leaf N D → Digest
  | .priv l => hashOf sha "ce1/leaf/private" (enc l.salt ++ enc (nameHash sha (key l.decl)) ++
      enc (declHash sha (header l.decl)) ++ enc (declHash sha l.decl) ++
      enc (axiomsHash sha l.axioms))
  | .pub l => hashOf sha "ce1/leaf/public" (enc (nameHash sha (key l.entry)) ++
      enc (declHash sha l.entry) ++ enc (axiomsHash sha l.axioms) ++ enc l.origin)

/-! ## Trees -/

def node (a b : Digest) : Digest := hashOf sha "ce1/node" (enc a ++ enc b)
def empty : Digest := hashOf sha "ce1/empty" []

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

/-! ## Environment root -/

def envDeclLeaf (d : D) (A : List N) : Digest :=
  hashOf sha "ce1/leaf/env-decl" (enc (nameHash sha (key d)) ++ enc (declHash sha (header d)) ++
    enc (declHash sha d) ++ enc (axiomsHash sha A))

def envNameLeaf (n k : N) : Digest :=
  hashOf sha "ce1/leaf/env-name" (enc (nameHash sha n) ++ enc (nameHash sha k))

def envRoot (declRoot nameRoot : Digest) : Digest :=
  hashOf sha "ce1/env-root" (enc declRoot ++ enc nameRoot)

/-! ## A2, reduced to collisions -/

variable {sha}

theorem leaf_inj {l l' : Leaf N D} (h : leafHash sha l = leafHash sha l') :
    l = l' ∨ Collision sha := by
  cases l with
  | priv a =>
    cases l' with
    | pub b => exact .inr (hashOf_dom (by decide) h)
    | priv b =>
      rcases hashOf_eq h with ⟨-, hb⟩ | hc
      · simp only [List.append_assoc, enc_append_eq, enc_eq] at hb
        obtain ⟨hs, -, -, hd, hA⟩ := hb
        rcases hashOf_enc_inj hd with hd | hc
        · rcases hashOf_enc_inj hA with hA | hc
          · cases a; cases b; simp_all
          · exact .inr hc
        · exact .inr hc
      · exact .inr hc
  | pub a =>
    cases l' with
    | priv b => exact .inr (hashOf_dom (by decide) h)
    | pub b =>
      rcases hashOf_eq h with ⟨-, hb⟩ | hc
      · simp only [List.append_assoc, enc_append_eq, enc_eq] at hb
        obtain ⟨-, hd, hA, ho⟩ := hb
        rcases hashOf_enc_inj hd with hd | hc
        · rcases hashOf_enc_inj hA with hA | hc
          · cases a; cases b; simp_all
          · exact .inr hc
        · exact .inr hc
      · exact .inr hc

theorem node_inj {a b c d : Digest} (h : node sha a b = node sha c d) :
    (a = c ∧ b = d) ∨ Collision sha :=
  (hashOf_eq h).imp (fun ⟨_, h⟩ ↦ by simpa using h) id

theorem leaf_ne_node (l : Leaf N D) (a b : Digest) (h : leafHash sha l = node sha a b) :
    Collision sha := by
  cases l <;> exact hashOf_dom (by decide) h

theorem empty_ne_node (a b : Digest) (h : empty sha = node sha a b) : Collision sha :=
  hashOf_dom (by decide) h

theorem empty_ne_leaf (l : Leaf N D) (h : empty sha = leafHash sha l) : Collision sha := by
  cases l <;> exact hashOf_dom (by decide) h

end MarginModel.Formats
