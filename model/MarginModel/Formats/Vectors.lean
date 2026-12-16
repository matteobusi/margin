/-
# Formats: test vectors

Exact bytes for small values, checked by Lean's kernel. An implementation of the formats
must produce the same bytes.
-/
import MarginModel.Formats.Journal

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

end MarginModel.Formats
