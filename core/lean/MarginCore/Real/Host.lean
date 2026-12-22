/-
# The real host: what is still assumed

`core/src/real.rs` implements the core's `Host`: the syntax of declarations, their bytes,
and the input of each hash. It gets from outside only the trait `Outside`. This file has
all that the proofs assume of it:

* its SHA-256 is a function `sha`, and the byte strings hashed in the execution, `inputs`,
  do not collide (A5: `¬ CollisionIn sha inputs`). `keep O inputs` is how an execution that
  hashes only `inputs` is stated;
* `OutsideSays`: it takes as verified only receipts and signatures that are there. It
  speaks of bytes: of a journal's encoding, and of the message that an owner signs.

`Proofs/Real.lean` proves that `Real` then meets `Correct` and `Says` (`real_correct`).
-/
module

public import MarginCore.Real.CE
public import MarginCore.Host

@[expose] public section

namespace MarginCore

open Aeneas Aeneas.Std Result StrandsLean
open MarginModel hiding Input Opening Source Journal
open MarginModel.Formats
open margin_core

variable {S : Type}

/-- The core's host, over the outside `O`. -/
abbrev realHost (O : real.Outside S) : host.Host (real.Real S) ce.Name ce.Decl D32 KId Mod :=
  real.Real.Insts.Margin_coreHostHostNameDeclArrayU832KernelIdVecU8 O

open Classical in
/-- `O`, but a hash of a byte string that is not in `inputs` fails. So a function of the
core that returns with `keep O inputs` returns the same with `O`, and hashed only byte
strings in `inputs`. (This is clear, but not stated in Lean.) -/
noncomputable def keep (O : real.Outside S) (inputs : Set Bytes) : real.Outside S :=
  { O with sha256 := fun s ↦ if toBytes s.val ∈ inputs then O.sha256 s else fail .panic }

/-- `O.sha256` computes `sha`, and hashes only byte strings in `inputs`. -/
def Hashes (O : real.Outside S) (sha : Bytes → Digest) (inputs : Set Bytes) : Prop :=
  ∀ {s r}, O.sha256 s = ok r → toBytes s.val ∈ inputs ∧ dg r = sha (toBytes s.val)

theorem keep_hashes {O : real.Outside S} {sha : Bytes → Digest} {inputs : Set Bytes}
    (h : ∀ {s r}, O.sha256 s = ok r → dg r = sha (toBytes s.val)) : Hashes (keep O inputs) sha inputs := by
  intro s r hs
  simp only [keep] at hs
  split at hs
  · exact ⟨‹_›, h hs⟩
  · simp at hs

/-- The bytes that the approval of `j` for purpose `p` signs: the purpose's domain, then
the journal's hash. -/
def approvalBytes (sha : Bytes → Digest) (p : Formats.Purpose) (j : Jr) : Bytes :=
  enc p.domain ++ enc (hashOf sha "ce1/journal" (enc j))

/-- The purposes, as layer 2's. -/
def purposeOf : Formats.Purpose → MarginModel.Purpose
  | .publish => .publish
  | .cite => .cite

/-- **`h` says only what messages `w` show** (A1, A2), in bytes. A receipt that it verified
is one of a run that committed a journal: its bytes are the journal's encoding. A
signature that it verified approves a journal: the signed bytes are that approval's. -/
structure OutsideSays (O : real.Outside S) (sha : Bytes → Digest) (inputs : Set Bytes)
    (W : Ideal ce.Name ce.Expr ce.Decl D32 KId Mod) (h : S) (w : Msg) : Prop where
  receipt : ∀ {image s}, O.receipt h image s = ok true →
    ∃ j : Jr, toBytes s.val = enc j ∧ Msg.zk (W.image image) (.jr (W.journal j)) ⊏ w
  signed : ∀ {owner s}, O.signed h owner s = ok true →
    ∃ p j, toBytes s.val = approvalBytes sha p j ∧ hashIn "ce1/journal" (enc j) ∈ inputs ∧
      Msg.sig (W.principal owner) (approval (purposeOf p) (W.journal j)) ⊏ w
  lists_signed : ∀ {key l}, O.lists_signed h key l = ok true →
    Msg.sig (W.principal key) (.lists (W.lists l)) ⊏ w

end MarginCore
