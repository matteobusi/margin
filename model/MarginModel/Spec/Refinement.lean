/-
# Layer 2 refines layer 1

The whole link between the two layers. For a setting `X`, under A6 (the trust lists the
verifier relies on are correct), layer 1's parameters are:

* the guest `guest` (A4), whose private input is an `Input`; which runs show the same
  (`SameView`), or the same but for sealed leaves (`Sealed`, `blind`);
* the kernels `kernels`: a statement is an entry read in an environment, which a kernel
  checked if it accepted the module that declares it; the base is the environment's safe
  declarations with allowed axioms (`envBase`);
* a receipt claims the entries of its public leaves, read as a reader reads them
  (`claims`); its owner is `J.owner`, and the modules of others it uses are `J.uses`;
* the verifier is shown entries, read the same way (`shownStmts`), and accepts if its
  checks hold (`VAccepts`). It admits a receipt if every check but `allLeaves` holds:
  those do not look at the statements (`margin_admits_accepted`).

`margin` is the refinement, so layer 1's P1–P8 hold for Margin. `marginNeeded`, with only
the checks the proof needs, is a step to it. **`margin_fills` is the one place to read
what `margin` fills in.**

**What soundness gives a reader** (`shown_true`): under all the assumptions, the shown
statements are true, read as a reader reads them (`ShownTrue`). This is where layer 1's
"checked" becomes "true": layer 1's truth (`Refinement.truth`) applies, as Margin's sound
kernels are sound in layer 1's sense (`kernels_sound`) and its base is true
(`envBase_true`). The assumptions can all hold (`Sanity.toy_assumptions`), so `ShownTrue`
is not true just because no setting meets them.
-/
module

public import MarginModel.Spec.Proofs.Verifier
public import MarginModel.Spec.Proofs.Checked
public import MarginModel.Abstract.Properties

@[expose] public section

namespace MarginModel

open Abstract StrandsLean

variable {σ : Syntax}

/-- Entries `shown`, read in environment `e` as a reader reads them: as the environment's
declarations, or as other entries of `shown`. -/
noncomputable def shownStmts (P : Params σ) (e : Hash) (shown : List (Entry σ)) :
    List (kernels P).Stmt :=
  shown.map (close P e (readerMeaning P e shown))

/-- The verifier accepts only receipts of good images that list a kernel, shown exactly
what they claim. -/
theorem margin_accepts_claims {X : Setting σ} (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V)
    {L : TrustLists} {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)}
    (hauth : Authentic X.KP X.Ap sigs)
    (hacc : ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown) :
    X.Good i ∧ J.kernels ≠ [] ∧
      shownStmts X.P J.env shown = (claims X.P i J : List (kernels X.P).Stmt) := by
  refine ⟨accepts_good lists hauth hacc, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (hacc .configOK (by decide)).1
    obtain ⟨k, -, hk⟩ := hacc .policy (by decide) c hc
    exact List.ne_nil_of_mem hk
  have hself : J.self = i := hacc .selfId (by decide)
  simp only [claims, hself, accepts_goodEnv lists hauth hacc, and_self, ↓reduceIte, ifaceOf_eq (hacc .allLeaves (by decide)), shownStmts]
  congr

/-- **A run names the owners of its dependencies**, and those they name. -/
theorem margin_run_names_deps {P : Params σ} (inp : Input P) {d : Journal} (hd : d ∈ inp.deps) :
    ∀ a ∈ d.owner :: d.uses.map (·.2.2), a ∈ (out P inp).owner :: (out P inp).uses.map (·.2.2) := by
  intro a ha
  by_cases ho : a = inp.owner
  · exact ho ▸ List.mem_cons_self
  refine List.mem_cons_of_mem _ (List.mem_map.2 ?_)
  simp only [out, P.mem_arrange, List.mem_flatMap, usesOf, List.mem_filter]
  rcases List.mem_cons.1 ha with rfl | ha
  · exact ⟨_, ⟨d, hd, List.mem_cons_self, by simpa using ho⟩, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    exact ⟨u, ⟨d, hd, List.mem_cons_of_mem _ hu, by simpa using ho⟩, rfl⟩

/-- What a run's root shows without some keys: the root of its other leaves. -/
theorem blindRoot_out {P : Params σ} (inp : Input P) (m : ℕ) (ks : List ℕ) :
    blindRoot P m ks (out P inp).iface = P.C.commit (unsealed P m ks (ifaceLeaves P inp)) := by
  have hex : ∃ ls : List (Leaf σ), P.C.commit ls = (out P inp).iface := ⟨_, rfl⟩
  unfold blindRoot
  rw [dite_eq_left hex, P.C.commit_inj (hex.choose_spec.trans rfl : _ = P.C.commit (ifaceLeaves P inp))]

/-- **The guest hides sealed leaves**: two runs of a good image that agree but for leaves
sealed under `leafSalt m k`, `k ∈ ks`, commit journals with the same `blind m ks`. -/
theorem margin_sealed_blind {P : Params σ} {Good : Image → Prop} {run : Check → Prop} {i : Image}
    {w w' : Msg} {inp inp' : Input P} {J J' : Journal} {m : ℕ} {ks : List ℕ} (hG : Good i)
    (hr : (guestWith P Good run).Run i w inp (.jr J))
    (hr' : (guestWith P Good run).Run i w' inp' (.jr J')) (hs : Sealed m ks inp inp') :
    blind P m ks J = blind P m ks J' := by
  obtain ⟨hj, -⟩ := hr.2 hG
  obtain ⟨hj', -⟩ := hr'.2 hG
  cases hj; cases hj'
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hu, hl⟩ := hs
  refine Journal.mk.injEq .. ▸ ⟨h1, h7, h2, h3, hu, h4, h5, ?_, h6⟩
  rw [blindRoot_out, blindRoot_out, hl]

/-- What the receipt of a public run claims: its interface, read as a reader reads it. -/
theorem claims_out {P : Params σ} {i : Image} {inp : Input P} (hp : inp.isPublic = true)
    (hs : (out P inp).self = i) (hge : P.GoodEnv (out P inp).env) :
    claims P i (out P inp) = shownStmts P (out P inp).env inp.iface := by
  have hroot : P.C.commit (inp.iface.map .pub) = (out P inp).iface := by
    simp [out, ifaceLeaves, hp]
  simp only [claims, hs, hge, and_self, ↓reduceIte, ifaceOf_eq hroot, shownStmts]
  congr

/-- **The verifier is complete**: if every check but `allLeaves` holds of a journal that
a run over a correct environment committed (whatever the leaves), the verifier accepts it, shown the run's
interface; so shown all that the receipt claims. -/
theorem margin_admits_accepted {P : Params σ} {V : Policy} {L : TrustLists} {sigs : Msg} {i : Image}
    {inp : Input P} (run : VCheck → Prop)
    (hadm : ∀ c, run c → c ≠ .allLeaves → c.holds P V L sigs i (out P inp) []) (hpub : run .isPublic)
    (hself : run .selfId) (hge : P.GoodEnv (out P inp).env) :
    ∃ shown, claims P i (out P inp) = shownStmts P (out P inp).env shown ∧
      ∀ c, run c → c.holds P V L sigs i (out P inp) shown := by
  have hp : inp.isPublic = true := hadm .isPublic hpub (by decide)
  refine ⟨inp.iface, claims_out hp (hadm .selfId hself (by decide)) hge, fun c hc ↦ ?_⟩
  by_cases hne : c = .allLeaves
  · subst hne
    show P.C.commit _ = _
    simp [out, ifaceLeaves, hp]
  · have := hadm c hc hne
    cases c <;> first | exact absurd rfl hne | exact this

/-- **Margin refines the protocol**, under A6, with only the checks the proof needs: an
image that runs them, and a verifier that runs them. -/
noncomputable def marginNeeded (X : Setting σ) (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) :
    Refinement (guestWith X.P X.Good Check.Needed) X.Good X.KP X.Ap (kernels X.P) TrustLists where
  claims := claims X.P
  base J := envBase X.P J.env
  kernels J := J.kernels
  Accepts L stmts sigs i J := ∃ shown, stmts = shownStmts X.P J.env shown ∧
    ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown
  owner J := J.owner
  uses J := J.uses.map fun u ↦ (u.2.2, fun d ↦ (d.iface, d.module, d.owner) = u)
  Admits L sigs i J := X.GoodEnv J.env ∧ ∀ c : VCheck, c.Needed → c ≠ .allLeaves → c.holds X.P X.V L sigs i J []
  SameView := SameView
  Sealed := Sealed
  blind := blind X.P
  accepts_claims hauth hacc :=
    let ⟨_, hs, hc⟩ := hacc
    let ⟨hG, hne, he⟩ := margin_accepts_claims lists hauth hc
    ⟨hG, hne, hs.trans he⟩
  accepts_approved {_ _ _ i J} hauth hacc hv := by
    obtain ⟨shown, -, hc⟩ := hacc
    have hG := accepts_good lists hauth hc
    obtain ⟨hown, htree⟩ := valid_inv (guest_preserves fun _ h ↦ h) hG hv J rfl
      (hc .selfId (by decide))
    obtain ⟨-, -, -, -, -, huses⟩ := htree (accepts_goodEnv lists hauth hc) [] (by simp)
    refine ⟨hown (hc .isPublic (by decide)), fun u hu hk ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    obtain ⟨d, hd, hap⟩ := huses t ht hk
    exact ⟨d, hd, congrArg (·.2.2) hd, hap⟩
  admits_accepted hG hr hadm := by
    obtain ⟨hj, -⟩ := hr.2 hG
    cases hj
    exact margin_admits_accepted _ hadm.2 (by decide) (by decide) hadm.1
  run_names_deps hG hr d hd := by
    obtain ⟨hj, -⟩ := hr.2 hG
    cases hj
    intro a ha
    simp only [owners, List.map_map, Function.comp_def] at ha ⊢
    exact margin_run_names_deps _ hd a ha
  claims_checked hG hv := margin_claims_checked (fun _ h ↦ h) hG hv
  proof_free hG hr hr' hs := margin_proof_free hG hr hr' hs
  sealed_blind hG hr hr' hs := margin_sealed_blind hG hr hr' hs

/-- **Margin refines the protocol**, under A6, with every check: Margin's image (`guest`)
runs only as one with the needed checks does, and its verifier (`VAccepts`) accepts only
what one with the needed checks accepts. -/
noncomputable def margin (X : Setting σ) (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) :
    Refinement (guest X.P X.Good) X.Good X.KP X.Ap (kernels X.P) TrustLists :=
  (marginNeeded X lists).restrict id id
    (fun L stmts sigs i J ↦ ∃ shown, stmts = shownStmts X.P J.env shown ∧
      VAccepts X.P X.V L sigs i J shown)
    (fun _ _ _ _ h ↦ ⟨h.1, fun hi ↦ ⟨(h.2 hi).1, fun c _ ↦ (h.2 hi).2 c trivial⟩⟩)
    (fun _ _ _ _ _ ⟨shown, hs, h⟩ ↦ ⟨shown, hs, fun c _ ↦ h c⟩)
    (fun _ ↦ rfl)
    (fun L sigs i J ↦ X.GoodEnv J.env ∧ ∀ c : VCheck, c ≠ .allLeaves → c.holds X.P X.V L sigs i J [])
    (fun hG hr hadm ↦ by
      obtain ⟨hj, -⟩ := hr.2 hG
      cases hj
      obtain ⟨shown, hs, hc⟩ := margin_admits_accepted (fun _ ↦ True) (fun c _ ↦ hadm.2 c) trivial trivial hadm.1
      exact ⟨shown, hs, fun c ↦ hc c trivial⟩)

/-- **What layer 1's words mean for Margin**: everything `margin` fills in, on one page.

* P1, P2: a receipt claims `claims X.P i J`: the entries its interface root commits to,
  read as a reader reads them; the base is the environment; the kernels are those the
  journal lists. What it is for them to accept a statement is `kernels X.P`.
* P3, P4: the owner, and the modules of other owners, are those the journal names.
* P1, P5: the verifier accepts if all its checks hold (`VAccepts`), and admits if all do
  but the one that looks at the statements, and the environment is correct.
* P6, P7: what runs show is `SameView`; what they show without the keys of some leaves is
  `Sealed` and `blind`. -/
theorem margin_fills (X : Setting σ) (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) :
    (margin X lists).claims = claims X.P ∧
    (margin X lists).base = (fun J ↦ envBase X.P J.env) ∧
    (margin X lists).kernels = Journal.kernels ∧
    (margin X lists).owner = Journal.owner ∧
    (margin X lists).uses =
      (fun J ↦ J.uses.map fun u ↦ (u.2.2, fun d ↦ (d.iface, d.module, d.owner) = u)) ∧
    (margin X lists).Accepts = (fun L stmts sigs i J ↦
      ∃ shown, stmts = shownStmts X.P J.env shown ∧ VAccepts X.P X.V L sigs i J shown) ∧
    (margin X lists).Admits = (fun L sigs i J ↦
      X.GoodEnv J.env ∧ ∀ c : VCheck, c ≠ .allLeaves → c.holds X.P X.V L sigs i J []) ∧
    (margin X lists).SameView = SameView ∧
    (margin X lists).Sealed = Sealed ∧
    (margin X lists).blind = blind X.P :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **What it is for statements to hold, in layer 2.** Every shown statement is true, its
names read as a reader reads them (`readerMeaning`: as declarations of the journal's
environment, or as other shown statements). True for every way of giving meaning to
statements (`S`) and every set of kernels taken as sound (`Sound`) for which all the
assumptions hold (`Assumptions`). -/
def ShownTrue (X : Setting σ) (J : Journal) (shown : List (Entry σ)) : Prop :=
  ∀ (S : Semantics σ) (Sound : Kernel → Prop), Assumptions X S Sound →
    ∀ e ∈ shown, S.Holds (readerMeaning X.P J.env shown) e

variable {B : Bundle Strand}

/-- **What a refinement gives a reader.** Let `R` be any refinement of layer 1 with Margin's
kernels and base: this layer's, or a lower one's. If its verifier accepts, and the needed
checks hold, then the shown statements are true. This is layer 1's truth
(`Refinement.truth`) for `R`: the policy makes one kernel sound (A7, `kernels_sound`), and the
base is true (A6, `envBase_true`). -/
theorem refinement_shown_true (X : Setting σ) {I A : Type} {G : Guest I}
    (R : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V → Refinement G X.Good X.KP X.Ap (kernels X.P) A)
    (hkernels : ∀ l, (R l).kernels = Journal.kernels)
    (hbase : ∀ l, (R l).base = fun J ↦ envBase X.P J.env)
    (hE : Execution G X.Good X.KP X.Ap B) {a : A} {L : TrustLists} {sigs : Msg} {i : Image}
    {J : Journal} {shown : List (Entry σ)} (received : Received B sigs i J)
    (hacc : ∀ l, (R l).Accepts a (shownStmts X.P J.env shown) sigs i J)
    (hchecks : ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown) : ShownTrue X J shown := by
  intro S Sound A e he
  obtain ⟨c, hc, hcs⟩ := A.sound_policy
  obtain ⟨k, hkc, hk⟩ := hchecks .policy (by decide) c hc
  have hge := accepts_goodEnv A.lists (received_authentic hE received) hchecks
  have htrue := (R A.lists).truth hE received (hacc A.lists)
    ⟨k, hkernels A.lists ▸ hk, kernels_sound A.meaning_local A.envs_correct A.kernels_sound hge (hcs k hkc)⟩
    (hbase A.lists ▸ fun _ ↦ envBase_true A.meaning_local A.envs_correct hge)
  exact shown_holds A.meaning_local A.envs_correct.closed hge
    (htrue _ (List.mem_map_of_mem he) rfl)

/-- For an image that runs at least the needed checks and a verifier that runs at least the
needed ones. -/
theorem shown_true_needed (X : Setting σ)
    (hE : Execution (guestWith X.P X.Good Check.Needed) X.Good X.KP X.Ap B) {L : TrustLists}
    {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)} (received : Received B sigs i J)
    (hacc : ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown) : ShownTrue X J shown :=
  refinement_shown_true X (marginNeeded X) (fun _ ↦ rfl) (fun _ ↦ rfl) hE received
    (fun _ ↦ ⟨shown, rfl, hacc⟩) hacc

/-- **What soundness gives a reader**: if a verifier accepts, the shown statements are
true. -/
theorem shown_true (X : Setting σ) (hE : Execution (guest X.P X.Good) X.Good X.KP X.Ap B)
    {L : TrustLists} {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)}
    (received : Received B sigs i J) (hacc : VAccepts X.P X.V L sigs i J shown) :
    ShownTrue X J shown :=
  refinement_shown_true X (margin X) (fun _ ↦ rfl) (fun _ ↦ rfl) hE received
    (fun _ ↦ ⟨shown, rfl, hacc⟩) fun c _ ↦ hacc c

end MarginModel
