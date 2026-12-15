/-
The verifier: signed trust lists, kernel policy, and leaves opened against the interface
root. The end-to-end theorem.
-/
import MarginModel.Protocol

namespace MarginModel

open StrandsLean Node Bundle

/-- A verifier's configuration: the list signers it trusts and the threshold `k` of `k`
of `n`, the lowest list `sequence` it accepts, and its kernel policy (allow-list
clauses: a journal passes if it lists every kernel of some clause). -/
structure Policy where
  signers : List ℕ
  threshold : ℕ
  minSeq : ℕ
  require : List (List ℕ)

/-- An audit path, from the root down. -/
abbrev Path := List (Bool × ℕ)

/-- What the verifier checks before it accepts journal `J` of receipt `zk i (jr J)` with
the trust lists `L`, the signatures `sigs` on them, and the opened `leaves`. -/
def VAccepts (P : Params) (V : Policy) (L : TrustLists) (sigs : Msg) (i : ℕ) (J : Journal)
    (leaves : List (Entry × Path)) : Prop :=
  (∃ S : List ℕ, S.Nodup ∧ V.threshold ≤ S.length ∧ S ⊆ V.signers ∧
    ∀ s ∈ S, Msg.sig s (.lists L) ⊏ sigs) ∧
  V.minSeq ≤ L.sequence ∧
  (∃ ks, (i, ks) ∈ L.checkers) ∧
  J.env ∈ L.envs ∧
  J.isPublic = true ∧
  (∃ c ∈ V.require, c ⊆ J.kernels) ∧
  ∀ e ∈ leaves, P.H.climb e.2 (P.H.leaf e.1) = J.iface

/-- Correct trust lists (what A4 says of the lists honest signers sign): every listed
image is a build of Margin's guest, and every listed root is a correct environment. -/
def ListOK (Good GoodEnv : ℕ → Prop) (L : TrustLists) : Prop :=
  (∀ c ∈ L.checkers, Good c.1) ∧ ∀ e ∈ L.envs, GoodEnv e

variable {P : Params} {Good GoodEnv : ℕ → Prop} {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop}
  {B : Bundle Strand}

/-- **End-to-end soundness.** Assume that fewer than `threshold` of the verifier's list
signers are compromised, and that honest list signers sign only correct lists. If a
verifier in a bundle accepts `J`, then:

* the image is a build of Margin's guest and the environment is correct;
* there is a tree of runs over that environment in which every kernel the journal lists,
  and in particular every kernel of a clause of the verifier's policy, accepted every
  run; every module of another owner is in `uses` and approved by its owner;
* the owner approved `J`;
* every opened leaf is the public entry of a declaration of the final run, which passed
  the axiom policy and was accepted by every kernel the journal lists. -/
theorem verifier_sound (hB : IsBundle B) (hS : BundleInSS B (Space (guest P Good) KP Ap))
    {V : Policy}
    (hthr : ∀ S : List ℕ, S.Nodup → S ⊆ V.signers → (∀ s ∈ S, KP s) → S.length < V.threshold)
    (hsign : ∀ s L, s ∈ V.signers → Ap s (.lists L) → ListOK Good GoodEnv L)
    {L : TrustLists} {sigs : Msg} {i n0 : ℕ} {J : Journal} {leaves : List (Entry × Path)}
    (hv : (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B)
    (hacc : VAccepts P V L sigs i J leaves) :
    Good i ∧ GoodEnv J.env ∧
    TreeOK P i KP Ap J.kernels J.uses J ∧
    (∃ c ∈ V.require, TreeOK P i KP Ap c J.uses J) ∧
    (¬ KP J.owner → Ap J.owner (.jr J)) ∧
    ∃ inp : Input, J = out P i inp ∧
      (∀ k ∈ J.kernels, P.Accepts k inp.env inp.deps inp.user) ∧
      ∀ e ∈ leaves, ∃ d ∈ inp.user, e.1 = entryOf true d ∧ P.AxOK d := by
  obtain ⟨⟨S, hnd, hlen, hsub, hsigs⟩, -, ⟨ks, hck⟩, henv, hpub, ⟨c, hc, hcK⟩, hleaves⟩ := hacc
  -- one of the signers is honest
  obtain ⟨s, hsS, hs⟩ : ∃ s ∈ S, ¬ KP s := by
    by_contra h
    push Not at h
    exact absurd (hthr S hnd hsub h) (by omega)
  have h0 := first_mem hB hv Nat.one_pos
  have hok := hsign s L (hsub hsS) (sig_approved hB hS hs h0 (hsigs s hsS))
  have hG : Good i := hok.1 _ hck
  -- the receipt
  have hval := receipt_valid hB hS i _ hv (.jr J) (sub_refl _)
  have htree := tree_ok hG hval J rfl _ _ (fun _ h ↦ h) (fun _ h ↦ h)
  refine ⟨hG, hok.2 _ henv, htree,
    ⟨c, hc, tree_ok hG hval J rfl _ _ hcK (fun _ h ↦ h)⟩,
    fun ha ↦ final_approved hG hval hpub ha, ?_⟩
  -- the leaves
  clear hval
  revert hleaves hpub
  cases htree with
  | mk inp _ hk hax _ _ =>
    intro hpub hleaves
    refine ⟨inp, rfl, hk, fun e he ↦ ?_⟩
    have hmem := P.H.climb_sound e.1 e.2 _ (hleaves e he)
    simp only [Tree.mem_leaves_ofList, List.mem_map] at hmem
    obtain ⟨d, hd, hde⟩ := hmem
    have : inp.isPublic = true := hpub
    exact ⟨d, hd, by rw [← hde, this], hax d hd⟩

/-- **Public entries carry no proofs.** Every opened theorem leaf of an accepted receipt
has no body. -/
theorem leaves_proof_free {e : Entry} {d : Decl} (he : e = entryOf true d)
    (hthm : d.isThm = true) : e.body = none := by
  rw [he]; exact entryOf_public_thm hthm

end MarginModel
