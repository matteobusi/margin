/-
# Margin's protocol: the properties

Every property of the model, with its complete statement, checked against its proof in
`Proofs/`. The definitions are in `Protocol.lean`. The assumptions are:

* A1 (zero knowledge, knowledge soundness): `Subterm` (a receipt shows only its journal)
  and `Pen.prove` (a receipt is made only from a witness), in `Protocol.lean`;
* A2 (hash): `HashFn`, whose laws are `HashLaws` (which the formats satisfy without collisions);
* A3 (signatures): `Pen.key` and `Pen.sign`;
* A4 (trust lists): `TrustedLists`, for the verifier's format version;
* A5 (the guest is correct): `guest`, which runs every check for images in `Good`;
* A6 (kernels resolve names) and A7 (kernels are sound), for the kernels in `Sound`:
  `KernelsResolve` and `KernelsSound`, under the kernel contract the guest guarantees
  (K1: `WellScoped`; K3: `BuiltinsStd`; K4: no module axioms, from `axiomsOK`, `fresh`
  and A4; K5: axiom sets);
  `SoundPolicy`, the verifier's
  part (some clause of its policy has only sound kernels);
* A8 (meaning is local): `Semantics.Local`;
* A9 (statement-only openings are weaker): in `KernelsSound`, which holds over every
  completion (`Completes`) of the kernels' reading;
* correct environments (part of A4): `EnvsCorrect`, closed (`EnvsClosed`).

Other hypotheses are named in each statement: `KP` (compromised principals), `Ap` (what
each honest signer decides to sign), `Good`, `GoodEnv`.
-/
module

public import MarginModel.Proofs.Verifier

@[expose] public section

namespace MarginModel.Properties

open MarginModel StrandsLean

variable {σ : Syntax}

variable {P : Params σ} {Good GoodEnv : ℕ → Prop} {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop}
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

/-! ## Receipts are valid (the basis of P4) -/

/-- **Receipts are valid** (the basis of P4). Every receipt seen in an execution, for any image, is valid: a run
of that image made it; every signature in its witness by an uncompromised principal was
approved; and every receipt of the same image in its witness is valid, recursively. -/
theorem receipts_valid (G : Guest) (hE : Execution G KP Ap B) (i : ℕ) (j : Msg)
    (hs : Seen B (.zk i j)) : Valid G KP Ap i j :=
  let ⟨n, hn, h⟩ := hs; receipt_valid hE.1 hE.2 i n hn j h

/-! ## P3: privacy -/

/-- **Proofs are never transmitted.** A secret that only an honest prover's private
witness holds is never seen, although the prover publishes receipts over it.

This is weaker than P3 of `docs/protocol.md`, and holds by construction: no role sends a
secret, and a receipt does not contain its witness (A1). What does leave a run, leaves
and openings, are entries, which hold no proof (`entries_proof_free`); in particular no
leaf commits to a proof, so an opening confirms no guess about one. It says nothing about
what public definitions or axiom sets reveal, and it is not an indistinguishability
property: P3 is not proved here. -/
theorem proofs_not_transmitted (G : Guest) (hE : Execution G KP Ap B) (y : ℕ) :
    ¬ Seen B (.sec y) :=
  fun ⟨n, hn, h⟩ ↦ proofs_not_sent hE.1 hE.2 y n hn h

/-- **An opening shows one leaf** (by construction of the roles, like the above). A run's
salt is never seen, and the salt `s_k` of leaf
`k` of the run with salt `m` is seen only if an honest owner opened that leaf. The other
leaves of an audit path show only their hashes, and without their salts these confirm no
guess about them (that a salted hash hides what it hashes is not modelled: hashes are
numbers).

`(m, k)` names one leaf only if no two runs share a salt: **each module run needs a fresh
salt.** With a salt reused, leaf `k` of a later run has the salt of leaf `k` of an
earlier one, and whoever had the earlier opening can confirm guesses about it. -/
theorem openings_show_one_leaf (G : Guest) (hE : Execution G KP Ap B) :
    (∀ m, ¬ Seen B (.salt m)) ∧
    ∀ m k, Seen B (.leafSalt m k) → ∃ i, (⟨(i, [⊕ .leafSalt m k]), 0⟩ : Node Strand) ∈ B :=
  ⟨fun m ⟨n, hn, h⟩ ↦ salt_not_sent hE.1 hE.2 m n hn h,
    fun _ _ ⟨_, hn, h⟩ ↦ leafSalt_opened hE.1 hE.2 hn h⟩

/-- Theorems mean their statement only: entries, which are what leaves commit and openings
show, carry no proof. -/
theorem entries_proof_free (d : Decl σ) (hthm : d.isThm = true) :
    (meaning d).body = none :=
  meaning_thm hthm

/-! ## Openings -/

/-- An audit path that takes the hash of leaf `l` to the root of tree `t` proves that `l`
is in `t`. -/
theorem openings_sound (H : HashFn σ) (l : Leaf σ) (p : Path) (t : Tree σ)
    (h : H.climb p (H.leaf l) = H.root t) : l ∈ t.leaves :=
  H.climb_sound l p t h

/-! ## End to end -/

/-- **End-to-end soundness.** Under A4, if a verifier in an execution received the
receipt `zk i (jr J)` and accepted it, with lists `L` and published leaves `shown`, then
everything in `Accepted` holds: a good image and environment, the approvals of the owner
and of every other owner whose modules were used, a good tree of runs for every kernel
`J` lists, with every other owner in it listed in `uses` (P2), leaves that are exactly the final interface, and (under A6) leaves that mean
what the kernels checked. -/
theorem verifier_sound (hE : Execution (guest P Good) KP Ap B) (V : Policy)
    (lists : TrustedLists KP Ap Good GoodEnv V) (L : TrustLists) (sigs : Msg) (i : ℕ)
    (J : Journal) (shown : List (Entry σ)) (received : Received B sigs i J)
    (hacc : VAccepts P V L sigs i J shown) :
    Accepted P Good GoodEnv KP Ap V i J shown :=
  let ⟨_, hv⟩ := received
  verifier_sound_with (fun _ _ ↦ trivial) hE.1 hE.2 lists.1 lists.2 hv (fun c _ ↦ hacc c)

/-- **Every published leaf is attributed.** Each was declared by a run of the final run's
tree whose owner is the journal's owner or an owner listed in `uses`, and so (with
`Accepted.uses_approved`) an owner who approved a module of theirs, in whose tree the
run lies, being cited, if uncompromised. (Attribution is to owners: which of an owner's
modules is not stated.) A leaf is never a declaration nobody in the tree made. -/
theorem published_attributed (hE : Execution (guest P Good) KP Ap B) (V : Policy)
    (lists : TrustedLists KP Ap Good GoodEnv V) (L : TrustLists) (sigs : Msg) (i : ℕ)
    (J : Journal) (shown : List (Entry σ)) (received : Received B sigs i J)
    (hacc : VAccepts P V L sigs i J shown) :
    ∃ inp, J = out P inp ∧ ∀ x ∈ shown, ∃ r, InTree P inp r ∧ x ∈ r.user.map meaning ∧
      (r.owner = J.owner ∨ ∃ u ∈ J.uses, u.2.2 = r.owner) := by
  obtain ⟨inp, hJ, hrun, howners, hshown, -⟩ :=
    (verifier_sound hE V lists L sigs i J shown received hacc).final_run
  refine ⟨inp, hJ, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hxr⟩ := hrun.pool_declared x (hrun.iface_pool (hshown ▸ hx))
  refine ⟨r, hr, hxr, ?_⟩
  by_cases ho : r.owner = J.owner
  · exact .inl ho
  · exact .inr (howners r hr ho)

/-- **Published theorems are true**, for any semantics `S` of statements in which meaning
is local (A8). Under A4, if some clause of the verifier's policy has only kernels that
resolve names (A6) and are sound for `S` (A7), and environments are correct, every
published leaf holds, its names read as a reader reads them: as the environment's
declarations, or as the other published leaves. -/
theorem published_true (hE : Execution (guest P Good) KP Ap B) (V : Policy)
    (lists : TrustedLists KP Ap Good GoodEnv V) (S : Semantics σ) (meaning_local : S.Local)
    (Sound : ℕ → Prop) (sound_policy : SoundPolicy V Sound)
    (kernels_resolve : KernelsResolve P Sound) (kernels_sound : KernelsSound P S Sound)
    (envs_correct : EnvsCorrect P S GoodEnv) (L : TrustLists) (sigs : Msg) (i : ℕ) (J : Journal)
    (shown : List (Entry σ)) (received : Received B sigs i J)
    (hacc : VAccepts P V L sigs i J shown) :
    ∀ e ∈ shown, S.Holds (readerMeaning P J.env shown) e :=
  let ⟨_, hv⟩ := received
  shown_holds (fun _ _ ↦ trivial) hE.1 hE.2 lists.1 lists.2 sound_policy meaning_local
    kernels_resolve
    kernels_sound envs_correct hv (fun c _ ↦ hacc c)

/-! ## The assumptions are never vacuous because of the configuration

A property is worthless if its assumptions cannot hold. What the verifier can check about
them, it checks (`configOK`); the rest is about the world (keys, kernels, environments).
For every configuration `configOK` accepts, A4 holds with nobody compromised and signers
that sign correct lists; for one it refuses (threshold `0`), A4 cannot hold, so the
properties would say nothing. -/

theorem lists_satisfiable (P : Params σ) (V : Policy) (L : TrustLists)
    (sigs : Msg) (i : ℕ) (J : Journal) (shown : List (Entry σ))
    (hcfg : VCheck.configOK.holds P V L sigs i J shown) (Good GoodEnv : ℕ → Prop)
    (hL : ListOK Good GoodEnv V.format L) :
    TrustedLists (fun _ ↦ False) (fun _ m ↦ m = .lists L) Good GoodEnv V := by
  refine ⟨fun S _ _ hS ↦ ?_, fun s L' _ h ↦ ?_⟩
  · cases S with
    | nil => exact hcfg.2.1
    | cons s _ => exact absurd (hS s (List.mem_cons_self ..)) id
  · cases h; exact hL

theorem lists_unsatisfiable (V : Policy) (h : V.threshold = 0) (KP : ℕ → Prop)
    (Ap : ℕ → Msg → Prop) (Good GoodEnv : ℕ → Prop) : ¬ TrustedLists KP Ap Good GoodEnv V :=
  fun hl ↦ absurd (hl.1 [] List.nodup_nil (List.nil_subset _) (by simp)) (by omega)

/-! ## Checks the properties do not need

Both properties hold for an image that skips the checks `depsPrivate`, `depsUsed`,
`userKinds`, `exportsIn`, `coneEnv` and `kernelsNonempty`, and a verifier that skips
`configOK`, `listsOK`, `recent` and `kernelsListed`. (`userKinds` is only redundant for what the model has: it
also refuses `unsafe`, `partial`, `Quot` and nested blocks, which the model lacks.)
`Sanity/` breaks a property without each of the other checks. -/

theorem verifier_sound_needed_only (hE : Execution (guestWith P Good Check.Needed) KP Ap B)
    (V : Policy) (lists : TrustedLists KP Ap Good GoodEnv V) (L : TrustLists) (sigs : Msg)
    (i : ℕ) (J : Journal) (shown : List (Entry σ)) (received : Received B sigs i J)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown) :
    Accepted P Good GoodEnv KP Ap V i J shown :=
  let ⟨_, hv⟩ := received
  verifier_sound_with (fun _ h ↦ h) hE.1 hE.2 lists.1 lists.2 hv hacc

theorem published_true_needed_only (hE : Execution (guestWith P Good Check.Needed) KP Ap B)
    (V : Policy) (lists : TrustedLists KP Ap Good GoodEnv V) (S : Semantics σ)
    (meaning_local : S.Local) (Sound : ℕ → Prop) (sound_policy : SoundPolicy V Sound)
    (kernels_resolve : KernelsResolve P Sound) (kernels_sound : KernelsSound P S Sound)
    (envs_correct : EnvsCorrect P S GoodEnv) (L : TrustLists)
    (sigs : Msg) (i : ℕ) (J : Journal) (shown : List (Entry σ)) (received : Received B sigs i J)
    (hacc : ∀ c : VCheck, c.Needed → c.holds P V L sigs i J shown) :
    ∀ e ∈ shown, S.Holds (readerMeaning P J.env shown) e :=
  let ⟨_, hv⟩ := received
  shown_holds (fun _ h ↦ h) hE.1 hE.2 lists.1 lists.2 sound_policy meaning_local
    kernels_resolve
    kernels_sound envs_correct hv hacc

end MarginModel.Properties
