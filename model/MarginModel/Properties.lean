/-
# Margin's protocol: the properties

Every property of the model, with its full statement. Each is checked against its proof
in `Proofs/`: if a statement here differed from what is proved, this file would not
build. The definitions are in `Protocol.lean`.

The assumptions of `docs/protocol.md` are:

* A1 (zero knowledge, knowledge soundness): `Subterm` (a receipt shows only its journal)
  and `Pen.prove` (a receipt is made only from a witness), in `Protocol.lean`;
* A2 (hash): the fields of `HashFn`;
* A3 (signatures): `Pen.key` and `Pen.sign`;
* A4 (trust lists): the hypotheses `fewer_compromised` and `signers_honest` of
  `verifier_sound` below;
* A5 (the guest is correct): `guest`, which runs `Spec` for images in `Good`.

Other hypotheses are named in each statement: `KP` (compromised principals), `Ap` (what
each honest signer decides to sign), `Good`, `GoodEnv`.
-/
import MarginModel.Proofs.Verifier

namespace MarginModel.Properties

open MarginModel StrandsLean

variable {P : Params} {Good GoodEnv : ℕ → Prop} {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop}
  {B : Bundle Strand}

/-! ## Signatures and keys -/

/-- The key of an uncompromised principal is never seen. -/
theorem keys_secret (G : Guest) (hE : Execution G KP Ap B) (a : ℕ) (ha : ¬ KP a) :
    ¬ Seen B (.priv a) :=
  fun ⟨n, hn, h⟩ ↦ key_secret hE.1 hE.2 ha n hn h

/-- A signature of an uncompromised principal that is seen was approved by it. -/
theorem signatures_authentic (G : Guest) (hE : Execution G KP Ap B) (a : ℕ) (m : Msg)
    (ha : ¬ KP a) (hs : Seen B (.sig a m)) : Ap a m :=
  let ⟨_, hn, h⟩ := hs; sig_approved hE.1 hE.2 ha hn h

/-! ## P1, P2, P4: receipts -/

/-- **P1 + P2 + P4.** Every receipt seen in an execution, for any image, is valid: a run
of that image made it; every signature in its witness by an uncompromised principal was
approved; and every receipt of the same image in its witness is valid, recursively. -/
theorem receipts_valid (G : Guest) (hE : Execution G KP Ap B) (i : ℕ) (j : Msg)
    (hs : Seen B (.zk i j)) : Valid G KP Ap i j :=
  let ⟨n, hn, h⟩ := hs; receipt_valid hE.1 hE.2 i n hn j h

/-- **The tree theorem.** A receipt of a good image (a build of Margin's guest) with
journal `J` that is seen in an execution has a good tree of runs: every run passed steps
1–4; every kernel that `J` lists accepted every run; every module of another owner in the
tree is listed in `J.uses` and, if its owner is uncompromised, was approved by that
owner. -/
theorem receipt_tree_ok (hE : Execution (guest P Good) KP Ap B) (i : ℕ) (hG : Good i)
    (J : Journal) (hs : Seen B (.zk i (.jr J))) : TreeOK P i KP Ap J.kernels J.uses J :=
  let ⟨_, hn, h⟩ := hs; (receipt_tree hE.1 hE.2 hG hn h).1

/-- **Final approval.** If that journal is public, its owner, if uncompromised, approved
it. -/
theorem final_owner_approved (hE : Execution (guest P Good) KP Ap B) (i : ℕ) (hG : Good i)
    (J : Journal) (hs : Seen B (.zk i (.jr J))) (hpub : J.isPublic = true)
    (ha : ¬ KP J.owner) : Ap J.owner (.jr J) :=
  let ⟨_, hn, h⟩ := hs; (receipt_tree hE.1 hE.2 hG hn h).2 hpub ha

/-! ## P3: privacy -/

/-- **Proofs are never transmitted.** A secret that only an honest prover's private
witness holds is never seen, although the prover publishes receipts over it.

This is weaker than P3 of `docs/protocol.md`. It follows from the roles: no role sends a
secret, and a receipt does not contain its witness (A1). It says nothing about what
deterministic commitments (interface roots, axiom sets, public definitions) reveal about
the proofs, and it is not an indistinguishability property: P3 is not proved here. -/
theorem proofs_not_transmitted (G : Guest) (hE : Execution G KP Ap B) (y : ℕ) :
    ¬ Seen B (.sec y) :=
  fun ⟨n, hn, h⟩ ↦ proofs_not_sent hE.1 hE.2 y n hn h

/-- Public theorem entries carry no proof. -/
theorem public_entries_proof_free (d : Decl) (hthm : d.isThm = true) :
    (entryOf true d).body = none :=
  entryOf_public_thm hthm

/-! ## Openings -/

/-- An audit path that takes the hash of entry `e` to the root of tree `t` proves that
`e` is in `t`. -/
theorem openings_sound (H : HashFn) (e : Entry) (p : Path) (t : Tree)
    (h : H.climb p (H.leaf e) = H.root t) : e ∈ t.leaves :=
  H.climb_sound e p t h

/-! ## End to end -/

/-- **End-to-end soundness.** Assume (A4) that fewer than `threshold` of the verifier's
list signers are compromised, and that honest list signers sign only correct lists. If a
verifier strand in an execution accepts journal `J` of a receipt of image `i`, with lists
`L`, signatures `sigs` and opened `leaves`, then:

1. image `i` is a build of Margin's guest, and the environment of `J` is correct;
2. the tree of runs behind `J` is good for the kernels `J` lists; in particular, for every
   clause of the verifier's policy, some kernel of that clause accepted every run;
3. the owner of `J`, if uncompromised, approved `J`;
4. the final run had input `inp` with `J = out P i inp`; every kernel `J` lists accepted
   its declarations; and every opened leaf is the public entry of one of its declarations,
   which passed the axiom policy. -/
theorem verifier_sound (hE : Execution (guest P Good) KP Ap B) (V : Policy)
    (fewer_compromised : ∀ S : List ℕ, S.Nodup → S ⊆ V.signers → (∀ s ∈ S, KP s) →
      S.length < V.threshold)
    (signers_honest : ∀ s L, s ∈ V.signers → Ap s (.lists L) → ListOK Good GoodEnv L)
    (L : TrustLists) (sigs : Msg) (i n0 : ℕ) (J : Journal) (leaves : List (Entry × Path))
    (hv : (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B)
    (hacc : VAccepts P V L sigs i J leaves) :
    Good i ∧ GoodEnv J.env ∧
    TreeOK P i KP Ap J.kernels J.uses J ∧
    (∀ c ∈ V.require, ∃ k ∈ c, TreeOK P i KP Ap [k] J.uses J) ∧
    (¬ KP J.owner → Ap J.owner (.jr J)) ∧
    ∃ inp : Input, J = out P i inp ∧
      (∀ k ∈ J.kernels, P.Accepts k inp.env inp.deps inp.user) ∧
      ∀ e ∈ leaves, ∃ d ∈ inp.user, e.1 = entryOf true d ∧ P.AxOK d :=
  MarginModel.verifier_sound hE.1 hE.2 fewer_compromised signers_honest hv hacc

end MarginModel.Properties
