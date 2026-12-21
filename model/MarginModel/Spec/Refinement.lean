/-
# Layer 2 refines layer 1

The whole link between the two layers. For a setting `X`, under A4 (the trust lists the
verifier relies on are correct), layer 1's parameters are:

* the guest `guest` (A5), whose private input is an `Input`; two inputs have the same
  shape if they differ only in proofs (`SameShape`);
* the kernels `kernels`: a statement is an entry read in an environment, which a kernel
  checked if it accepted the module that declares it; the base is the environment's safe
  declarations with allowed axioms (`envBase`);
* a receipt claims the entries of its public leaves, read as a reader reads them
  (`claims`); its owner is `J.owner`, and the modules of others it uses are `J.uses`;
* the verifier is shown entries, read the same way (`shownStmts`), and accepts if its
  checks hold (`VAccepts`). It admits a receipt if every check but `allLeaves` holds:
  those do not look at the statements (`margin_admits_accepted`).

`margin` is the refinement, so layer 1's soundness and zero knowledge hold for Margin.
`marginNeeded`, with only the checks the proof needs, is a step to it.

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

/-- The verifier accepts only receipts of good images, shown exactly what they claim. -/
theorem margin_accepts_claims {X : Setting σ} (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V)
    {L : TrustLists} {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)}
    (hauth : Authentic X.KP X.Ap sigs)
    (hacc : ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown) :
    X.Good i ∧ shownStmts X.P J.env shown = (claims X.P i J : List (kernels X.P).Stmt) := by
  refine ⟨accepts_good lists hauth hacc, ?_⟩
  have hself : J.self = i := hacc .selfId (by decide)
  simp only [claims, hself, ↓reduceIte, ifaceOf_eq (hacc .allLeaves (by decide)), shownStmts]
  congr

/-- **A run names the owners of its dependencies**, and those they name. -/
theorem margin_run_names_deps {P : Params σ} (inp : Input P) {d : Journal} (hd : d ∈ inp.deps) :
    ∀ a ∈ d.owner :: d.uses.map (·.2.2), a ∈ (out P inp).owner :: (out P inp).uses.map (·.2.2) := by
  intro a ha
  by_cases ho : a = inp.owner
  · exact ho ▸ List.mem_cons_self
  refine List.mem_cons_of_mem _ (List.mem_map.2 ?_)
  simp only [out, List.mem_dedup, List.mem_flatMap, usesOf, List.mem_filter]
  rcases List.mem_cons.1 ha with rfl | ha
  · exact ⟨_, ⟨d, hd, List.mem_cons_self, by simpa using ho⟩, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    exact ⟨u, ⟨d, hd, List.mem_cons_of_mem _ hu, by simpa using ho⟩, rfl⟩

/-- The leaves of a run's root are its interface leaves. -/
theorem leavesOf_out {P : Params σ} (inp : Input P) : leavesOf P (out P inp) = ifaceLeaves P inp := by
  have hex : ∃ ls : List (Leaf σ), P.C.commit ls = (out P inp).iface := ⟨_, rfl⟩
  simp only [leavesOf, hex, ↓reduceDIte]
  exact P.C.commit_inj hex.choose_spec

/-- Two lists that agree except at `k` agree once `k` is taken out. -/
theorem eraseIdx_agree {α : Type} {l l' : List α} {k : ℕ} (h : ∀ n, n ≠ k → l[n]? = l'[n]?) : l.eraseIdx k = l'.eraseIdx k := by
  apply List.ext_getElem?
  intro n
  simp only [List.getElem?_eraseIdx]
  split
  · exact h n (by omega)
  · exact h (n + 1) (by omega)

/-- In a module run, `blind` takes leaf `k` out of the root. -/
theorem blind_out {P : Params σ} {inp : Input P} {k : ℕ} (hpriv : inp.isPublic = false)
    (hk : k < inp.iface.length) :
    blind P inp.salt k (out P inp) =
      { out P inp with iface := P.C.commit ((ifaceLeaves P inp).eraseIdx k) } := by
  have h : (leavesOf P (out P inp))[k]? = some (.priv (P.leafSalt inp.salt k) inp.iface[k]) := by
    rw [leavesOf_out]
    simp [ifaceLeaves, hpriv, List.getElem?_mapIdx, List.getElem?_eq_getElem hk]
  unfold blind
  rw [h]
  simp [leavesOf_out]

/-- **The guest hides a sealed leaf**: two runs of a good image on inputs sealed under
`leafSalt m k` commit journals with the same `blind m k`. -/
theorem margin_sealed_blind {P : Params σ} {Good : Image → Prop} {run : Check → Prop} {i : Image}
    {w w' : Msg} {inp inp' : Input P} {J J' : Journal} {m k : ℕ} (hG : Good i)
    (hr : (guestWith P Good run).Run i w inp (.jr J))
    (hr' : (guestWith P Good run).Run i w' inp' (.jr J')) (hs : Sealed m k inp inp') :
    blind P m k J = blind P m k J' := by
  obtain ⟨hj, -⟩ := hr.2 hG
  obtain ⟨hj', -⟩ := hr'.2 hG
  cases hj; cases hj'
  obtain ⟨⟨heq, hlen, hk, hagree⟩, hpriv, rfl⟩ := hs
  have hpub' : inp'.isPublic = false := by
    have := congrArg Input.isPublic heq
    simp only at this
    rw [← this]; exact hpriv
  have hsalt : inp.salt = inp'.salt := by
    have := congrArg Input.salt heq
    simpa using this
  rw [blind_out hpriv hk, hsalt, blind_out hpub' (hlen ▸ hk)]
  have hl : (ifaceLeaves P inp).eraseIdx k = (ifaceLeaves P inp').eraseIdx k :=
    eraseIdx_agree fun n hn ↦ by
      simp [ifaceLeaves, hpriv, hpub', List.getElem?_mapIdx, hagree n hn, hsalt]
  rw [hl]
  cases inp; cases inp'
  simp only [Input.mk.injEq, true_and] at heq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  simp only at hlen
  simp [out, hlen]

/-- What the receipt of a public run claims: its interface, read as a reader reads it. -/
theorem claims_out {P : Params σ} {i : Image} {inp : Input P} (hp : inp.isPublic = true)
    (hs : (out P inp).self = i) :
    claims P i (out P inp) = shownStmts P (out P inp).env inp.iface := by
  have hroot : P.C.commit (inp.iface.map .pub) = (out P inp).iface := by
    simp [out, ifaceLeaves, hp]
  simp only [claims, hs, ↓reduceIte, ifaceOf_eq hroot, shownStmts]
  congr

/-- **The verifier is complete**: if every check but `allLeaves` holds of a journal that
a run committed (whatever the leaves), the verifier accepts it, shown the run's
interface; so shown all that the receipt claims. -/
theorem margin_admits_accepted {P : Params σ} {V : Policy} {L : TrustLists} {sigs : Msg} {i : Image}
    {inp : Input P} (run : VCheck → Prop)
    (hadm : ∀ c, run c → c ≠ .allLeaves → c.holds P V L sigs i (out P inp) []) (hpub : run .isPublic)
    (hself : run .selfId) :
    ∃ shown, claims P i (out P inp) = shownStmts P (out P inp).env shown ∧
      ∀ c, run c → c.holds P V L sigs i (out P inp) shown := by
  have hp : inp.isPublic = true := hadm .isPublic hpub (by decide)
  refine ⟨inp.iface, claims_out hp (hadm .selfId hself (by decide)), fun c hc ↦ ?_⟩
  by_cases hne : c = .allLeaves
  · subst hne
    show P.C.commit _ = _
    simp [out, ifaceLeaves, hp]
  · have := hadm c hc hne
    cases c <;> first | exact absurd rfl hne | exact this

/-- **Margin refines the protocol**, under A4, with only the checks the proof needs: an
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
  Admits L sigs i J := ∀ c : VCheck, c.Needed → c ≠ .allLeaves → c.holds X.P X.V L sigs i J []
  SameShape := SameShape
  Sealed := Sealed
  blind := blind X.P
  accepts_claims hauth hacc :=
    let ⟨_, hs, hc⟩ := hacc
    let ⟨hG, he⟩ := margin_accepts_claims lists hauth hc
    ⟨hG, hs.trans he⟩
  accepts_approved {_ _ _ i J} hauth hacc hv := by
    obtain ⟨shown, -, hc⟩ := hacc
    have hG := accepts_good lists hauth hc
    obtain ⟨hown, htree⟩ := valid_inv (guest_preserves fun _ h ↦ h) hG hv J rfl
      (hc .selfId (by decide))
    obtain ⟨-, -, -, -, -, huses⟩ := htree [] (by simp)
    refine ⟨hown (hc .isPublic (by decide)), fun u hu hk ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    obtain ⟨d, hd, hap⟩ := huses t ht hk
    exact ⟨d, hd, congrArg (·.2.2) hd, hap⟩
  admits_accepted hG hr hadm := by
    obtain ⟨hj, -⟩ := hr.2 hG
    cases hj
    exact margin_admits_accepted _ hadm (by decide) (by decide)
  run_names_deps hG hr d hd := by
    obtain ⟨hj, -⟩ := hr.2 hG
    cases hj
    intro a ha
    simp only [owners, List.map_map, Function.comp_def] at ha ⊢
    exact margin_run_names_deps _ hd a ha
  claims_checked hG hv := margin_claims_checked (fun _ h ↦ h) hG hv
  proof_free hG hr hr' hs := margin_proof_free hG hr hr' hs
  sealed_blind hG hr hr' hs := margin_sealed_blind hG hr hr' hs

/-- **Margin refines the protocol**, under A4, with every check: Margin's image (`guest`)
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
    (fun L sigs i J ↦ ∀ c : VCheck, c ≠ .allLeaves → c.holds X.P X.V L sigs i J [])
    (fun hG hr hadm ↦ by
      obtain ⟨hj, -⟩ := hr.2 hG
      cases hj
      obtain ⟨shown, hs, hc⟩ := margin_admits_accepted (fun _ ↦ True) (fun c _ ↦ hadm c) trivial trivial
      exact ⟨shown, hs, fun c ↦ hc c trivial⟩)

/-- **What it is for statements to hold, in layer 2.** Every shown statement is true, its
names read as a reader reads them (`readerMeaning`: as declarations of the journal's
environment, or as other shown statements). True for every way of giving meaning to
statements (`S`) and every set of kernels taken as sound (`Sound`) for which all the
assumptions hold (`Assumptions`). -/
def ShownTrue (X : Setting σ) (J : Journal) (shown : List (Entry σ)) : Prop :=
  ∀ (S : Semantics σ) (Sound : Kernel → Prop), Assumptions X S Sound →
    ∀ e ∈ shown, S.Holds (readerMeaning X.P J.env shown) e

variable {B : Bundle Strand}

/-- **What soundness gives a reader**, for an image that runs at least the needed checks
and a verifier that runs at least the needed ones: if a verifier accepts, the shown
statements are true. Layer 1's soundness says each was checked by every kernel the
journal lists; the policy makes one of them sound (A7, `kernels_sound`); the base is
true (A4, `envBase_true`); so layer 1's truth (`Refinement.truth`) applies. -/
theorem shown_true_needed (X : Setting σ)
    (hE : Execution (guestWith X.P X.Good Check.Needed) X.Good X.KP X.Ap B) {L : TrustLists}
    {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)} (received : Received B sigs i J)
    (hacc : ∀ c : VCheck, c.Needed → c.holds X.P X.V L sigs i J shown) : ShownTrue X J shown := by
  intro S Sound A e he
  obtain ⟨c, hc, hcs⟩ := A.sound_policy
  obtain ⟨k, hkc, hk⟩ := hacc .policy (by decide) c hc
  have hge := accepts_goodEnv A.lists (received_authentic hE received) hacc
  have htrue := (marginNeeded X A.lists).truth hE received ⟨shown, rfl, hacc⟩
    ⟨k, hk, kernels_sound A.meaning_local A.envs_correct A.kernels_sound hge (hcs k hkc)⟩
    (fun _ ↦ envBase_true A.meaning_local A.envs_correct hge)
  exact shown_holds A.meaning_local A.envs_correct.closed hge
    (htrue _ (List.mem_map_of_mem he) rfl)

/-- **What soundness gives a reader**: if a verifier accepts, the shown statements are
true. -/
theorem shown_true (X : Setting σ) (hE : Execution (guest X.P X.Good) X.Good X.KP X.Ap B)
    {L : TrustLists} {sigs : Msg} {i : Image} {J : Journal} {shown : List (Entry σ)}
    (received : Received B sigs i J) (hacc : VAccepts X.P X.V L sigs i J shown) :
    ShownTrue X J shown :=
  shown_true_needed X (hE.mono (g := id) fun _ _ _ _ (h : (guest X.P X.Good).Run _ _ _ _) ↦
      ⟨h.1, fun hi ↦ ⟨(h.2 hi).1, fun c _ ↦ (h.2 hi).2 c trivial⟩⟩)
    received fun c _ ↦ hacc c

end MarginModel
