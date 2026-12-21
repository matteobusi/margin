/-
# Layer 2: the properties

Margin's properties, with their complete statements, for a setting `X` (`Setting`).
Layer 1's goal holds for Margin (`margin`, in `Refinement.lean`): soundness and zero
knowledge. Its other properties (keys, signatures, valid receipts, openings) hold here
too. Here, stated directly:

* `published_true`: what soundness gives a reader, published theorems are true;
* `leaf_hidden`: a private leaf stays hidden from whoever was not given its opening
  (with A2h, hiding commitments);
* `verifier_sound`: where an accepted receipt comes from (`Accepted`: images,
  environment, approvals, the tree of runs), under A4 only.

Where the assumptions are: A1 and A3 in `Abstract/Protocol.lean`; A2 is `Commitment`
(`Data.lean`), and A2h is stated at `leaf_hidden`; A5 is `guest` (`Guest.lean`); A4 and A7–A9 are `Assumptions`
(`Meaning.lean`), of which `verifier_sound` takes only A4 (`lists`). The README says who
guarantees each.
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

/-! ## Hiding a private leaf -/

/-- `LeafOnly k inp inp'`: two inputs that differ only in leaf `k` of their interface,
and in their declarations (the one leaf `k` comes from, and every proof). -/
def LeafOnly (k : ℕ) (inp inp' : Input P) : Prop :=
  {inp with user := [], iface := []} = {inp' with user := [], iface := []} ∧
    inp.iface.length = inp'.iface.length ∧ k < inp.iface.length ∧
    ∀ n, n ≠ k → inp.iface[n]? = inp'.iface[n]?

/-- **A private leaf stays hidden from whoever was not given its opening.** Two runs of a
good image, in a module run, on inputs that differ only in leaf `k` (`LeafOnly`), commit
journals that are equal except for the interface root. The two roots commit the same
leaves except leaf `k`, which both salt with the same `leafSalt m k`. In an execution in
which no owner opens leaf `k` of the run with salt `m`, nobody sees that salt.

**Assumption A2h (hiding commitment)**, not modelled: a root shows nothing about a leaf
whose salt one does not have. With it, the two runs look the same to everyone in the
execution, the attacker included. A2h is about the hash (salted leaves, a per-leaf salt
on every audit path), as A1 is about the zero-knowledge proofs; a symbolic model can only
assume it. -/
theorem leaf_hidden (X : Setting σ) (hE : Execution (guest X.P X.Good) X.Good X.KP X.Ap B)
    {k : ℕ} {i : Image} {w w' : Msg} {inp inp' : Input X.P} {j j' : Msg}
    (hG : X.Good i) (hr : (guest X.P X.Good).Run i w inp j) (hr' : (guest X.P X.Good).Run i w' inp' j')
    (hpriv : inp.isPublic = false) (hs : LeafOnly k inp inp')
    (hclosed : ∀ n, (⟨(n, [⊕ .leafSalt inp.salt k]), 0⟩ : Node Strand) ∉ B) :
    ¬ Abstract.Seen B (.leafSalt inp.salt k) ∧
    ∃ J J', j = .jr J ∧ j' = .jr J' ∧ {J with iface := 0} = {J' with iface := 0} ∧
      ∃ ls ls', J.iface = X.P.C.commit ls ∧ J'.iface = X.P.C.commit ls' ∧
        ls.length = ls'.length ∧ (∀ n, n ≠ k → ls[n]? = ls'[n]?) ∧
        ∃ e e', ls[k]? = some (.priv (X.P.leafSalt inp.salt k) e) ∧
          ls'[k]? = some (.priv (X.P.leafSalt inp.salt k) e') := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := (Abstract.Properties.openings_show_one_leaf hE).2 _ _ h
    exact hclosed n hn
  obtain ⟨heq, hlen, hk, hagree⟩ := hs
  obtain ⟨rfl, -⟩ := hr.2 hG
  obtain ⟨rfl, -⟩ := hr'.2 hG
  cases inp; cases inp'
  simp only [Input.mk.injEq, true_and] at heq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  simp only at hpriv hlen hk hagree ⊢
  refine ⟨_, _, rfl, rfl, ?_, _, _, rfl, rfl, ?_, ?_, ?_⟩
  · simp [out, hlen]
  · simp [ifaceLeaves, hpriv, hlen]
  · intro n hn
    simp [ifaceLeaves, hpriv, List.getElem?_mapIdx, hagree n hn]
  · exact ⟨_, _, by simp [ifaceLeaves, hpriv, List.getElem?_mapIdx, List.getElem?_eq_getElem hk]; rfl,
      by simp [ifaceLeaves, hpriv, List.getElem?_mapIdx, List.getElem?_eq_getElem (hlen ▸ hk)]; rfl⟩

/-! ## Margin: end to end -/

/-- **Where an accepted receipt comes from.** In setting `X`, under A4, if a verifier in an execution
received the receipt `zk i (jr J)` and accepted it, with lists `L` and published leaves
`shown`, then everything in `Accepted` holds: a good image and environment, the approvals
of the owner and of every other owner whose modules were used, a good tree of runs for
every kernel `J` lists, with every other owner in it listed in `uses` (P2), leaves that
are exactly the final interface, and (if correct environments are closed) leaves that
mean what the kernels checked. -/
theorem verifier_sound (X : Setting σ) (hE : Execution (guest X.P X.Good) X.Good X.KP X.Ap B)
    (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) (L : TrustLists) (sigs : Msg)
    (i : Image) (J : Journal) (shown : List (Entry σ)) (received : Received B sigs i J)
    (hacc : VAccepts X.P X.V L sigs i J shown) :
    Accepted X i J shown :=
  received_accepted (fun _ _ ↦ trivial) lists hE received fun c _ ↦ hacc c

/-- **Every published leaf is attributed.** Each was declared by a run of the final run's
tree whose owner is the journal's owner or an owner listed in `uses`, and so (with
`Accepted.uses_approved`) an owner who approved a module of theirs, in whose tree the
run lies, being cited, if uncompromised. (Attribution is to owners: which of an owner's
modules is not stated.) A leaf is never a declaration nobody in the tree made. -/
theorem published_attributed (X : Setting σ) (hE : Execution (guest X.P X.Good) X.Good X.KP X.Ap B)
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
under all the assumptions (`Assumptions`: A4, A7–A9 for the kernels in `Sound`, correct
environments), every published leaf holds, its names read as a reader reads them: as the
environment's declarations, or as the other published leaves. -/
theorem published_true (X : Setting σ) (S : Semantics σ) (Sound : Kernel → Prop)
    (A : Assumptions X S Sound) (hE : Execution (guest X.P X.Good) X.Good X.KP X.Ap B)
    (L : TrustLists) (sigs : Msg) (i : Image) (J : Journal)
    (shown : List (Entry σ)) (received : Received B sigs i J)
    (hacc : VAccepts X.P X.V L sigs i J shown) :
    ∀ e ∈ shown, S.Holds (readerMeaning X.P J.env shown) e :=
  shown_true X hE received hacc S Sound A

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
    (hE : Execution (guestWith X.P X.Good Check.Needed) X.Good X.KP X.Ap B)
    (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) (L : TrustLists) (sigs : Msg)
    (i : Image) (J : Journal) (shown : List (Entry σ)) (received : Received B sigs i J)
    (hacc : ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown) :
    Accepted X i J shown :=
  received_accepted (fun _ h ↦ h) lists hE received hacc

theorem published_true_needed_only (X : Setting σ) (S : Semantics σ) (Sound : Kernel → Prop)
    (A : Assumptions X S Sound) (hE : Execution (guestWith X.P X.Good Check.Needed) X.Good X.KP X.Ap B)
    (L : TrustLists) (sigs : Msg) (i : Image) (J : Journal) (shown : List (Entry σ))
    (received : Received B sigs i J)
    (hacc : ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown) :
    ∀ e ∈ shown, S.Holds (readerMeaning X.P J.env shown) e :=
  shown_true_needed X hE received hacc S Sound A

end MarginModel.Properties
