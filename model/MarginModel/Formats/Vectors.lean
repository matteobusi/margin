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

/-- `Nat`. -/
def natName : Name := .str .anonymous "Nat"

example : enc natName = [0x01, 0x00, 0x03, 0x4e, 0x61, 0x74] := by decide +kernel

-- `axiom Nat : Type`: tag 0, then `ConstVal` (name, no universe parameters,
-- `Sort (succ zero)`), then `isUnsafe = false`.
example : enc (Decl.axiom ⟨natName, [], .sort (.succ .zero)⟩ false) =
    [0x00, 0x01, 0x00, 0x03, 0x4e, 0x61, 0x74, 0x00, 0x01, 0x01, 0x00, 0x00] := by
  decide +kernel

-- A domain, as it starts a hash input.
example : enc "ce1/node" = [0x08, 0x63, 0x65, 0x31, 0x2f, 0x6e, 0x6f, 0x64, 0x65] := by
  decide +kernel

end MarginModel.Formats
