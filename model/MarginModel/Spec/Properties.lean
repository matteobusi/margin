/-
# Layer 2: the properties

The properties of Margin's protocol, with their complete statements. Those of layer 1
(`Abstract/Properties.lean`: keys, signatures, valid receipts, privacy) hold here as
they hold for any guest. The end-to-end ones below are layer 1's `accepted_goal` for
Margin's refinement (`Refinement.lean`: `margin`, `marginNeeded`): they are its `Goal`,
split in two.

The assumptions are:

* A1 (zero knowledge, knowledge soundness): `Subterm` (a receipt shows only its journal)
  and `Pen.prove` (a receipt is made only from a witness), in `Abstract/Protocol.lean`;
* A2 (binding commitments): `Commitment`, of which layer 3's Merkle trees are one
  (`merkle`, from `HashLaws`, which the formats satisfy without collisions);
* A3 (signatures): `Pen.key` and `Pen.sign`;
* A4 (trust lists): `TrustedLists`, for the verifier's format version;
* A5 (the guest is correct): an image in `Good` is `guest`, which runs every check;
  it keeps `GoodTree` (`Preserves`, the obligation `guest` of the refinement);
* A6 (kernels resolve names) and A7 (kernels are sound), for the kernels in `Sound`:
  `KernelsResolve` and `KernelsSound`, under the kernel contract the guest guarantees
  (K1: `WellScoped`; K3: `BuiltinsStd`; K4: no module axioms, from `axiomsOK`, `fresh`
  and A4; K5: axiom sets); `SoundPolicy`, the verifier's part (some clause of its policy
  has only sound kernels);
* A8 (meaning is local): `Semantics.Local`;
* A9 (statement-only openings are weaker): in `KernelsSound`, which holds over every
  completion (`Completes`) of the kernels' reading;
* correct environments (part of A4): `EnvsCorrect`, closed (`EnvsClosed`).

The properties of Margin are stated for a setting `X` (`Setting`: the parameters, `Good`,
`GoodEnv`, `KP` (compromised principals), `Ap` (what each honest signer decides to sign)
and the verifier's configuration). Each takes only the assumptions it uses:
`verifier_sound` takes A4 (`lists`) alone; `published_true` takes all of them, bundled
(`Assumptions`).
-/
module

public import MarginModel.Spec.Refinement
public import MarginModel.Abstract.Properties

@[expose] public section

namespace MarginModel.Properties

open MarginModel StrandsLean

variable {σ : Syntax}

variable {P : Params σ} {Good : Image → Prop} {GoodEnv : Hash → Prop} {KP : Principal → Prop} {Ap : Principal → Msg → Prop}
  {B : Bundle Strand}

/-- Theorems mean their statement only: entries, which are what leaves commit and openings
show, carry no proof. -/
theorem entries_proof_free (d : Decl σ) (hthm : d.isThm = true) :
    (meaning d).body = none :=
  meaning_thm hthm

/-! ## Margin: end to end -/

/-- **End-to-end soundness.** In setting `X`, under A4, if a verifier in an execution
received the receipt `zk i (jr J)` and accepted it, with lists `L` and published leaves
`shown`, then everything in `Accepted` holds: a good image and environment, the approvals
of the owner and of every other owner whose modules were used, a good tree of runs for
every kernel `J` lists, with every other owner in it listed in `uses` (P2), leaves that
are exactly the final interface, and (under A6) leaves that mean what the kernels
checked. -/
theorem verifier_sound (X : Setting σ) (hE : Execution (guest X.P X.Good) X.KP X.Ap B)
    (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) (L : TrustLists) (sigs : Msg)
    (i : Image) (J : Journal) (shown : List (Entry σ)) (received : Received B sigs i J)
    (hacc : VAccepts X.P X.V L sigs i J shown) :
    Accepted X i J shown :=
  (Abstract.Properties.accepted_goal (margin X lists) hE ⟨L, shown⟩ sigs i J received hacc).1

/-- **Every published leaf is attributed.** Each was declared by a run of the final run's
tree whose owner is the journal's owner or an owner listed in `uses`, and so (with
`Accepted.uses_approved`) an owner who approved a module of theirs, in whose tree the
run lies, being cited, if uncompromised. (Attribution is to owners: which of an owner's
modules is not stated.) A leaf is never a declaration nobody in the tree made. -/
theorem published_attributed (X : Setting σ) (hE : Execution (guest X.P X.Good) X.KP X.Ap B)
    (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) (L : TrustLists) (sigs : Msg)
    (i : Image) (J : Journal) (shown : List (Entry σ)) (received : Received B sigs i J)
    (hacc : VAccepts X.P X.V L sigs i J shown) :
    ∃ inp, J = out X.P inp ∧ ∀ x ∈ shown, ∃ r, InTree X.P inp r ∧ x ∈ r.user.map meaning ∧
      (r.owner = J.owner ∨ ∃ u ∈ J.uses, u.2.2 = r.owner) := by
  obtain ⟨inp, hJ, hrun, howners, hshown, -⟩ :=
    (verifier_sound X hE lists L sigs i J shown received hacc).final_run
  refine ⟨inp, hJ, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hxr⟩ := hrun.pool_declared x (hrun.iface_pool (hshown ▸ hx))
  refine ⟨r, hr, hxr, ?_⟩
  by_cases ho : r.owner = J.owner
  · exact .inl ho
  · exact .inr (howners r hr ho)

/-- **Published theorems are true**, for any semantics `S` of statements. In setting `X`,
under all the assumptions (`Assumptions`: A4, A6–A9 for the kernels in `Sound`, correct
environments), every published leaf holds, its names read as a reader reads them: as the
environment's declarations, or as the other published leaves. -/
theorem published_true (X : Setting σ) (S : Semantics σ) (Sound : Kernel → Prop)
    (A : Assumptions X S Sound) (hE : Execution (guest X.P X.Good) X.KP X.Ap B)
    (L : TrustLists) (sigs : Msg) (i : Image) (J : Journal)
    (shown : List (Entry σ)) (received : Received B sigs i J)
    (hacc : VAccepts X.P X.V L sigs i J shown) :
    ∀ e ∈ shown, S.Holds (readerMeaning X.P J.env shown) e :=
  (Abstract.Properties.accepted_goal (margin X A.lists) hE ⟨L, shown⟩ sigs i J received
    hacc).2 S Sound A

/-! ## A4 can hold

A property is worthless if its assumptions cannot hold. For every verifier configuration
and every manifest whose entries, and the pinned ones, are correct, A4 holds with nobody
compromised and Margin's list key signing that manifest. -/

theorem lists_satisfiable (V : Policy) (L : TrustLists) (Good : Image → Prop) (GoodEnv : Hash → Prop)
    (hpin : ListOK Good GoodEnv V.format ⟨0, 0, V.pinnedImages, V.pinnedEnvs⟩)
    (hL : ListOK Good GoodEnv V.format L) :
    TrustedLists (fun _ ↦ False) (fun _ m ↦ m = .lists L) Good GoodEnv V :=
  ⟨hpin, fun _ ↦ ⟨id, fun L' h ↦ by cases h; exact hL⟩⟩

/-! ## Checks the properties do not need

Both properties hold for an image that skips the checks `depsPrivate`, `depsUsed`,
`exportsIn`, `coneEnv` and `kernelsNonempty`, and a verifier that skips `configOK`,
`listsOK`, `recent` and `kernelsListed`.
`Sanity/` breaks a property without each of the other checks. -/

theorem verifier_sound_needed_only (X : Setting σ)
    (hE : Execution (guestWith X.P X.Good Check.Needed) X.KP X.Ap B)
    (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) (L : TrustLists) (sigs : Msg)
    (i : Image) (J : Journal) (shown : List (Entry σ)) (received : Received B sigs i J)
    (hacc : ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown) :
    Accepted X i J shown :=
  (Abstract.Properties.accepted_goal (marginNeeded X lists) hE ⟨L, shown⟩ sigs i J received
    hacc).1

theorem published_true_needed_only (X : Setting σ) (S : Semantics σ) (Sound : Kernel → Prop)
    (A : Assumptions X S Sound) (hE : Execution (guestWith X.P X.Good Check.Needed) X.KP X.Ap B)
    (L : TrustLists) (sigs : Msg) (i : Image) (J : Journal) (shown : List (Entry σ))
    (received : Received B sigs i J)
    (hacc : ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown) :
    ∀ e ∈ shown, S.Holds (readerMeaning X.P J.env shown) e :=
  (Abstract.Properties.accepted_goal (marginNeeded X A.lists) hE ⟨L, shown⟩ sigs i J received
    hacc).2 S Sound A

end MarginModel.Properties
