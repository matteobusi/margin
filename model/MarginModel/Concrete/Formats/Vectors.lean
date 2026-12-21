/-
# Formats: test vectors

Exact bytes for small values, checked by Lean's kernel. An implementation of the formats
must produce the same bytes. SHA-256 is a parameter here: a vector for a hash gives the
exact bytes hashed (domain first), for given input digests; computing SHA-256 itself is
the library's job. Expected bytes are written with `rep n b` (`n` bytes `b`) and `ascii`
(the bytes of an ASCII text), never with the encoder.
-/
module

public import MarginModel.Concrete.Formats.Journal
public import MarginModel.Concrete.Formats.Input

@[expose] public section

namespace MarginModel.Formats

-- `uvar`: LEB128, shortest form.
example : enc (0 : ℕ) = [0x00] := by decide +kernel
example : enc (127 : ℕ) = [0x7f] := by decide +kernel
example : enc (128 : ℕ) = [0x80, 0x01] := by decide +kernel
example : enc (300 : ℕ) = [0xac, 0x02] := by decide +kernel

-- `u32`: little-endian.
example : enc (0x01020304 : UInt32) = [0x04, 0x03, 0x02, 0x01] := by decide +kernel

-- `str`: byte length, then UTF-8.
example : enc "Nat" = [0x03, 0x4e, 0x61, 0x74] := by decide +kernel
example : enc "λ" = [0x02, 0xce, 0xbb] := by decide +kernel

-- A domain, as it starts a hash input.
example : enc "ce1/node" = [0x08, 0x63, 0x65, 0x31, 0x2f, 0x6e, 0x6f, 0x64, 0x65] := by
  decide +kernel

-- Audit paths (RFC 9162 §2.1.3.2) in the tree of three leaves `[a, b, c]`, whose root is
-- `node(node(a, b), c)`: leaf 0 with siblings `[b, c]`, leaf 2 with sibling `[node(a, b)]`.
example (sha : Bytes → Digest) (a b c : Digest) :
    climbFrom sha 0 2 a [b, c] = some (node sha (node sha a b) c) := by
  simp [climbFrom]
example (sha : Bytes → Digest) (a b c : Digest) :
    climbFrom sha 2 2 c [node sha a b] = some (node sha (node sha a b) c) := by
  simp [climbFrom, shiftZeros]
example (sha : Bytes → Digest) (a b c : Digest) :
    root sha [a, b, c] = node sha (node sha a b) c := by
  have h3 : split 3 = 2 := by decide
  have h2 : split 2 = 1 := by decide
  simp [root.eq_1 sha [a, b, c], root.eq_1 sha [a, b], root.eq_1 sha [a], root.eq_1 sha [b],
    root.eq_1 sha [c], h3, h2]

namespace Vectors

/-- `n` bytes `b`. -/
def rep (n : ℕ) (b : UInt8) : Bytes := List.replicate n b
/-- The bytes of an ASCII text. -/
def ascii (s : String) : Bytes := s.toList.map (·.toNat.toUInt8)
/-- The digest of 32 bytes `b`. -/
def dg (b : UInt8) : Digest := ⟨rep 32 b, by simp [rep]⟩

variable (sha : Bytes → Digest)

-- Interior node and empty tree: the domain, then the two digests.
example : node sha (dg 1) (dg 2) = sha ([8] ++ ascii "ce1/node" ++ rep 32 1 ++ rep 32 2) := by
  unfold node hashOf hashIn; congr 1; decide +kernel
example : empty sha = sha ([9] ++ ascii "ce1/empty") := by unfold empty hashOf hashIn; congr 1; decide +kernel

-- RFC 9162 shapes: five leaves split 4 + 1, seven split 4 + 3 (and 3 split 2 + 1).
example (a b c d e : Digest) : root sha [a, b, c, d, e] =
    node sha (node sha (node sha a b) (node sha c d)) e := by
  simp [root.eq_1 sha [a, b, c, d, e], root.eq_1 sha [a, b, c, d], root.eq_1 sha [a, b],
    root.eq_1 sha [c, d], root.eq_1 sha [a], root.eq_1 sha [b], root.eq_1 sha [c],
    root.eq_1 sha [d], root.eq_1 sha [e], show split 5 = 4 by decide,
    show split 4 = 2 by decide, show split 2 = 1 by decide]
example (a b c d e f g : Digest) : root sha [a, b, c, d, e, f, g] =
    node sha (node sha (node sha a b) (node sha c d)) (node sha (node sha e f) g) := by
  simp [root.eq_1 sha [a, b, c, d, e, f, g], root.eq_1 sha [a, b, c, d],
    root.eq_1 sha [e, f, g], root.eq_1 sha [a, b], root.eq_1 sha [c, d], root.eq_1 sha [e, f],
    root.eq_1 sha [a], root.eq_1 sha [b], root.eq_1 sha [c], root.eq_1 sha [d],
    root.eq_1 sha [e], root.eq_1 sha [f], root.eq_1 sha [g], show split 7 = 4 by decide,
    show split 4 = 2 by decide, show split 3 = 2 by decide, show split 2 = 1 by decide]

-- A leaf's salt: the run's salt, then the index as `u32`.
example : leafSalt sha (dg 7) 2 = sha ([13] ++ ascii "ce1/leaf-salt" ++ rep 32 7 ++ [2, 0, 0, 0]) := by
  unfold leafSalt hashOf hashIn; congr 1; decide +kernel

-- What a private leaf is sorted by: the run's salt, then the name's hash.
example : leafOrder sha (dg 7) (dg 1) =
    sha ([14] ++ ascii "ce1/leaf-order" ++ rep 32 7 ++ rep 32 1) := by
  unfold leafOrder hashOf hashIn; congr 1; decide +kernel

-- A name-tree leaf: the name's hash, then its declaration key's hash.
example : nameLeafHash sha (dg 1, dg 2) =
    sha ([17] ++ ascii "ce1/leaf/env-name" ++ rep 32 1 ++ rep 32 2) := by
  unfold nameLeafHash hashOf hashIn; congr 1; decide +kernel

-- `env_root`: the declaration root and count, then the name root and count (`uvar`).
example : envRoot sha (dg 1) 3 (dg 2) 300 =
    sha ([12] ++ ascii "ce1/env-root" ++ rep 32 1 ++ [3] ++ rep 32 2 ++ [0xac, 0x02]) := by
  unfold envRoot hashOf hashIn; congr 1; decide +kernel

/-- A journal: one kernel, no dependencies, public, an empty note, two leaves. -/
def J : Journal where
  selfId := dg 1
  kernels := [⟨"lean4", "v4.20.0", ⟨rep 20 2, by simp [rep]⟩, dg 0, dg 3⟩]
  envRoot := dg 4
  owner := dg 5
  uses := [(dg 6, "Dep", dg 7)]
  module := "M"
  isPublic := true
  note := ""
  ifaceRoot := dg 8
  ifaceSize := 2

/-- Its bytes: the magic `MJ1`, then the fields in order (lists are a `uvar` count, then
the elements; a string, its `uvar` byte length, then UTF-8; a boolean, one byte). -/
def JBytes : Bytes :=
  ascii "MJ1" ++ rep 32 1 ++
  [1] ++ ([5] ++ ascii "lean4") ++ ([7] ++ ascii "v4.20.0") ++ rep 20 2 ++ rep 32 0 ++ rep 32 3 ++
  rep 32 4 ++ rep 32 5 ++
  [1] ++ rep 32 6 ++ ([3] ++ ascii "Dep") ++ rep 32 7 ++
  ([1] ++ ascii "M") ++ [1] ++ [0] ++ rep 32 8 ++ [2]

example : enc J = JBytes := by decide +kernel

-- The journal's hash, and what an owner signs to approve it, for each purpose.
example : journalHash sha J = sha ([11] ++ ascii "ce1/journal" ++ JBytes) := by
  unfold journalHash hashOf hashIn; congr 1; decide +kernel
example : approvalMsg sha .publish J = [14] ++ ascii "ce1/publish/v1" ++ (journalHash sha J).1 := by
  unfold approvalMsg; congr 1; decide +kernel
example : approvalMsg sha .cite J = [11] ++ ascii "ce1/cite/v1" ++ (journalHash sha J).1 := by
  unfold approvalMsg; congr 1; decide +kernel

-- An owner ID: the domain, then the 2592 bytes of the ML-DSA-87 public key.
example : ownerId sha ⟨rep 2592 3, List.length_replicate⟩ =
    sha ([19] ++ ascii "ce1/owner/ml-dsa-87" ++ rep 2592 3) := by
  unfold ownerId hashOf hashIn; congr 1; decide +kernel

-- A kernel's configuration: the domain, the configuration bytes (a `list` of bytes), then
-- the built-in names (a `list` of `str`).
example : configHash sha [0xaa, 0xbb] ["Nat.add"] =
    sha ([17] ++ ascii "ce1/kernel-config" ++ [2, 0xaa, 0xbb] ++ [1, 7] ++ ascii "Nat.add") := by
  unfold configHash hashOf hashIn; congr 1; decide +kernel

-- Kernel patches: zeros if none; otherwise the domain, then the `(file, contents)` list.
example : patchesHash sha [] = dg 0 := rfl
example : patchesHash sha [("a.rs", [1])] =
    sha ([18] ++ ascii "ce1/kernel-patches" ++ [1, 4] ++ ascii "a.rs" ++ [1, 1]) := by
  have h : patchesHash sha [("a.rs", [1])] = hashOf sha "ce1/kernel-patches" (enc [("a.rs", ([1] : Bytes))]) :=
    by simp [patchesHash]
  rw [h]; unfold hashOf hashIn; congr 1; decide +kernel

-- An audit path: index, size, siblings.
example : enc ({ index := 2, size := 3, siblings := [dg 9] } : AuditPath) =
    [2, 3, 1] ++ rep 32 9 := by decide +kernel

section Leaves

/-- A domain's bytes, checked once. -/
theorem dom_enc (s : String) (n : ℕ) (h : enc s = [n.toUInt8] ++ ascii s := by decide +kernel) :
    enc s = [n.toUInt8] ++ ascii s := h

variable {N E D : Type} [Codec N] [Codec D] [DeclForm N E D]

-- The leaves, for any CE: the domain, then the hashes in order.
example (d : D) (A : List N) : envDeclLeaf sha d A = sha ([17] ++ ascii "ce1/leaf/env-decl" ++
    (nameHash sha (key d)).1 ++ (declHash sha (header d)).1 ++ (declHash sha d).1 ++
    (axiomsHash sha A).1 ++ (namesHash sha (DeclForm.names d)).1) := by
  unfold envDeclLeaf hashOf hashIn; congr 1; rw [dom_enc "ce1/leaf/env-decl" 17]; simp [enc]
example (l : PubLeaf N D) : leafHash sha (.pub l) = sha ([15] ++ ascii "ce1/leaf/public" ++
    (nameHash sha (key l.entry)).1 ++ (declHash sha l.entry).1 ++ (axiomsHash sha l.axioms).1) := by
  unfold leafHash hashOf hashIn; rw [dom_enc "ce1/leaf/public" 15]; simp [enc]
example (l : PrivLeaf N D) : leafHash sha (.priv l) = sha ([16] ++ ascii "ce1/leaf/private" ++
    l.salt.1 ++ (nameHash sha (key l.entry)).1 ++ (declHash sha l.entry).1 ++
    (axiomsHash sha l.axioms).1) := by
  unfold leafHash hashOf hashIn; rw [dom_enc "ce1/leaf/private" 16]; simp [enc]
example (n : N) : nameHash sha n = sha ([8] ++ ascii "ce1/name" ++ enc n) := by
  unfold nameHash hashOf hashIn; congr 1; rw [dom_enc "ce1/name" 8]; simp
example (d : D) : declHash sha d = sha ([8] ++ ascii "ce1/decl" ++ enc d) := by
  unfold declHash hashOf hashIn; congr 1; rw [dom_enc "ce1/decl" 8]; simp
example (A : List N) : axiomsHash sha A = sha ([10] ++ ascii "ce1/axioms" ++ enc A) := by
  unfold axiomsHash hashOf hashIn; congr 1; rw [dom_enc "ce1/axioms" 10]; simp
example (ns : List N) : namesHash sha ns = sha ([9] ++ ascii "ce1/names" ++ enc ns) := by
  unfold namesHash hashOf hashIn; congr 1; rw [dom_enc "ce1/names" 9]; simp [enc]

end Leaves

end Vectors

end MarginModel.Formats
