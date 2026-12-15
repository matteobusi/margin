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
* A5 (the guest is correct): `guest`, which runs every check for images in `Good`;
* A6 (kernels resolve names) and A7 (kernels are sound): `KernelsResolve` and
  `KernelsSound`, hypotheses of the properties that need them;
* A8 (meaning is local): `Semantics.Local`, a hypothesis of `published_true`, which holds
  for every semantics `S` of statements that satisfies it.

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

/-- Theorems mean their statement only: public entries carry no proof. -/
theorem public_entries_proof_free (d : Decl) (hthm : d.isThm = true) (full : Bool) :
    (meaning full d).body = none :=
  meaning_thm hthm full

/-! ## Openings -/

/-- An audit path that takes the hash of leaf `l` to the root of tree `t` proves that `l`
is in `t`. -/
theorem openings_sound (H : HashFn) (l : Leaf) (p : Path) (t : Tree)
    (h : H.climb p (H.leaf l) = H.root t) : l ∈ t.leaves :=
  H.climb_sound l p t h

/-! ## End to end -/

/-- **End-to-end soundness.** Assume (A4) that fewer than `threshold` of the verifier's
list signers are compromised, and that honest list signers sign only correct lists. If a
verifier strand in an execution receives signatures `sigs` and the receipt `zk i (jr J)`,
and accepts with lists `L` and published leaves `shown`, then everything in `Accepted`
holds: a good image and environment, the owner's approval and those of every module of
another owner, a good tree of runs for every kernel `J` lists, leaves that are exactly
the final interface, and (if kernels resolve names) leaves that mean what the kernels
checked. -/
theorem verifier_sound (hE : Execution (guest P Good) KP Ap B) (V : Policy)
    (fewer_compromised : ∀ S : List ℕ, S.Nodup → S ⊆ V.signers → (∀ s ∈ S, KP s) →
      S.length < V.threshold)
    (signers_honest : ∀ s L, s ∈ V.signers → Ap s (.lists L) → ListOK Good GoodEnv L)
    (L : TrustLists) (sigs : Msg) (i n0 : ℕ) (J : Journal) (shown : List Shown)
    (hv : (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B)
    (hacc : VAccepts P V L sigs i J shown) :
    Accepted P Good GoodEnv KP Ap V i J shown :=
  verifier_sound_with (fun _ _ ↦ trivial) hE.1 hE.2 fewer_compromised signers_honest hv
    (fun c _ ↦ hacc c)

/-- **Published theorems are true**, for any semantics `S` of statements in which meaning
is local (A8). Under the hypotheses of `verifier_sound`, if kernels resolve names (A6)
and are sound for `S` (A7), and correct environments state only true things,
every published leaf holds, its names read as a reader reads them: as the environment's
declarations, or as the other published leaves. In particular, no published leaf states
`False`. -/
theorem published_true (hE : Execution (guest P Good) KP Ap B) (V : Policy)
    (fewer_compromised : ∀ S : List ℕ, S.Nodup → S ⊆ V.signers → (∀ s ∈ S, KP s) →
      S.length < V.threshold)
    (signers_honest : ∀ s L, s ∈ V.signers → Ap s (.lists L) → ListOK Good GoodEnv L)
    (S : Semantics) (meaning_local : S.Local)
    (kernels_resolve : KernelsResolve P) (kernels_sound : KernelsSound P S)
    (envs_true : EnvsTrue P S GoodEnv)
    (L : TrustLists) (sigs : Msg) (i n0 : ℕ) (J : Journal) (shown : List Shown)
    (hv : (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B)
    (hacc : VAccepts P V L sigs i J shown) :
    ∀ e ∈ shown, S.Holds (readerMeaning P J.env (shown.map (·.1))) e.1 :=
  shown_holds (fun _ _ ↦ trivial) hE.1 hE.2 fewer_compromised signers_honest
    meaning_local kernels_resolve
    kernels_sound envs_true hv (fun c _ ↦ hacc c)

/-! ## Checks the properties do not need

Both end-to-end properties hold for an image that skips the checks `depsPrivate`,
`exportsIn`, `coneEnv`, `defsInFull` and `namesUnique`, and a verifier that skips
`recent` and `kernelsListed`. The proofs use every other check; `Sanity/` breaks a
property without each of them but `openedDefsFull` (see `model/README.md`). -/

theorem verifier_sound_needed_only (hE : Execution (guestWith P Good Check.Needed) KP Ap B)
    (V : Policy)
    (fewer_compromised : ∀ S : List ℕ, S.Nodup → S ⊆ V.signers → (∀ s ∈ S, KP s) →
      S.length < V.threshold)
    (signers_honest : ∀ s L, s ∈ V.signers → Ap s (.lists L) → ListOK Good GoodEnv L)
    (L : TrustLists) (sigs : Msg) (i n0 : ℕ) (J : Journal) (shown : List Shown)
    (hv : (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown) :
    Accepted P Good GoodEnv KP Ap V i J shown :=
  verifier_sound_with (fun _ h ↦ h) hE.1 hE.2 fewer_compromised signers_honest hv hacc

theorem published_true_needed_only (hE : Execution (guestWith P Good Check.Needed) KP Ap B)
    (V : Policy)
    (fewer_compromised : ∀ S : List ℕ, S.Nodup → S ⊆ V.signers → (∀ s ∈ S, KP s) →
      S.length < V.threshold)
    (signers_honest : ∀ s L, s ∈ V.signers → Ap s (.lists L) → ListOK Good GoodEnv L)
    (S : Semantics) (meaning_local : S.Local)
    (kernels_resolve : KernelsResolve P) (kernels_sound : KernelsSound P S)
    (envs_true : EnvsTrue P S GoodEnv)
    (L : TrustLists) (sigs : Msg) (i n0 : ℕ) (J : Journal) (shown : List Shown)
    (hv : (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr J)]), 1⟩ : Node Strand) ∈ B)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown) :
    ∀ e ∈ shown, S.Holds (readerMeaning P J.env (shown.map (·.1))) e.1 :=
  shown_holds (fun _ h ↦ h) hE.1 hE.2 fewer_compromised signers_honest
    meaning_local kernels_resolve
    kernels_sound envs_true hv hacc

end MarginModel.Properties
