/-
# Layer 1: other properties

Properties of every execution, for any journals, trust lists and guest, so for every
layer (proofs in `Proofs.lean`). They use only A1 and A3. The goal is not here: it is in
`Protocol.lean` (`Refinement`).
-/
module

public import MarginModel.Abstract.Proofs

@[expose] public section

namespace MarginModel.Abstract.Properties

open MarginModel.Abstract StrandsLean

variable {J L : Type} [DecidableEq J] [DecidableEq L] {G : Guest J L} {Good : Image → Prop} {KP : Principal → Prop}
  {Ap : Principal → Msg J L → Prop} {B : Bundle (Strand J L)}

/-! ## Signatures and keys -/

/-- The key of an uncompromised principal is never seen. -/
theorem keys_secret (hE : Execution G Good KP Ap B) (a : Principal) (ha : ¬ KP a) :
    ¬ Seen B (.priv a) :=
  fun ⟨n, hn, h⟩ ↦ key_secret hE.bundle hE.inSS ha n hn h

/-- A signature of an uncompromised principal that is seen was approved by it. -/
theorem signatures_authentic (hE : Execution G Good KP Ap B) (a : Principal) (m : Msg J L)
    (ha : ¬ KP a) (hs : Seen B (.sig a m)) : Ap a m :=
  let ⟨_, hn, h⟩ := hs; sig_approved hE.bundle hE.inSS ha hn h

/-! ## Receipts -/

/-- **Receipts are valid** (the basis of P4). Every receipt seen in an execution, for any
image, is valid: a run of that image made it; the signatures in its witness are
authentic; and every receipt of the same image in its witness is valid, recursively. Or
the image is not good: the attacker made it. -/
theorem receipts_valid (hE : Execution G Good KP Ap B) (i : Image) (j : Msg J L)
    (hs : Seen B (.zk i j)) : Valid G Good KP Ap i j :=
  let ⟨n, hn, h⟩ := hs; receipt_valid hE.bundle hE.inSS i n hn j h

/-- **What a verifier receives is authentic.** The signatures a verifier in an execution
received are authentic: each signature in them by an uncompromised principal was
approved by that principal. -/
theorem received_authentic (hE : Execution G Good KP Ap B) (sigs : Msg J L) (i : Image) (j : J)
    (received : Received B sigs i j) : Authentic KP Ap sigs :=
  Abstract.received_authentic hE received

/-! ## P3: privacy (partly) -/

/-- **Proofs are never transmitted.** A secret that only an honest prover's private
witness holds is never seen, although the prover publishes receipts over it.

This holds by construction: no role sends a secret, and a receipt does not contain its
witness (A1). It is not an indistinguishability property: P3 is not proved here. -/
theorem proofs_not_transmitted (hE : Execution G Good KP Ap B) (y : ℕ) :
    ¬ Seen B (.sec y) :=
  fun ⟨n, hn, h⟩ ↦ proofs_not_sent hE.bundle hE.inSS y n hn h

/-- **An opening shows one leaf** (by construction of the roles, like the above). A run's
salt is never seen, and the salt `s_k` of leaf `k` of the run with salt `m` is seen only
if an honest owner opened that leaf.

`(m, k)` names one leaf only if no two runs share a salt: **each module run needs a fresh
salt.** With a salt reused, leaf `k` of a later run has the salt of leaf `k` of an
earlier one, and whoever had the earlier opening can confirm guesses about it. -/
theorem openings_show_one_leaf (hE : Execution G Good KP Ap B) :
    (∀ m, ¬ Seen B (.salt m)) ∧
    ∀ m k, Seen B (.leafSalt m k) → ∃ i, (⟨(i, [⊕ .leafSalt m k]), 0⟩ : Node (Strand J L)) ∈ B :=
  ⟨fun m ⟨n, hn, h⟩ ↦ salt_not_sent hE.bundle hE.inSS m n hn h,
    fun _ _ ⟨_, hn, h⟩ ↦ leafSalt_opened hE.bundle hE.inSS hn h⟩

end MarginModel.Abstract.Properties
