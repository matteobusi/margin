/-
# Algorithms: honest roles agree

Completeness where two roles must agree on bytes they compute separately:

* **owner and citer**: the owner of a module run opens leaf `k` of its interface: the
  leaf's salt and the commitment's proof, computed from its own run (`openLeaf`). The citer's
  `openedOnRoot` accepts it (`openLeaf_ok`);
* **guest and verifier**: a public journal that `run` commits passes every check of
  `verify` about the receipt: it is public, it is the image's, and its leaves are as
  many as it says, in strictly increasing name-hash order, with its root (`receipt_checks`).
  The other checks are about the lists and the configuration.
-/
module

public import MarginModel.Concrete.Algorithms.Guest

@[expose] public section

namespace MarginModel.Algorithms

open MarginModel

variable {σ : Syntax} {P : Params σ} {nh : NameHash σ}

/-! ## Owner and citer -/

/-- **The owner's opening** of leaf `k` of its run `inp`: the journal, the leaf's salt,
and the commitment's proof for it. -/
def openLeaf (P : Params σ) (inp : Input P) (k : ℕ) : Option (Source P) :=
  (P.C.prove (ifaceLeaves P inp) k).map fun p ↦ ⟨out P inp, P.leafSalt inp.salt k, p⟩

/-- **Honest openings pass**: in a module run, the opening of leaf `k`, whose entry is `e`,
verifies against the journal's interface root, as the citer's `openedOnRoot` requires. -/
theorem openLeaf_ok (P : Params σ) (inp : Input P) (hpriv : inp.isPublic = false) (k : ℕ)
    (e : Entry σ) (he : inp.iface[k]? = some e) :
    ∃ s, openLeaf P inp k = some s ∧ s.dep = out P inp ∧
      P.C.verify s.dep.iface (.priv s.salt e) s.proof = true := by
  have hl : (ifaceLeaves P inp)[k]? = some (.priv (P.leafSalt inp.salt k) e) := by
    simp [ifaceLeaves, hpriv, List.getElem?_mapIdx, he]
  obtain ⟨p, hp, hc⟩ := P.C.prove_ok hl
  exact ⟨⟨out P inp, P.leafSalt inp.salt k, p⟩, by simp [openLeaf, hp], rfl, hc⟩

/-! ## Guest and verifier -/

theorem cone_sublist (E : List (Entry σ)) (roots : List σ.Name) : (cone E roots).Sublist E := by
  unfold cone
  cases h : E.length with
  | zero => exact List.nil_sublist _
  | succ n => rw [Function.iterate_succ_apply']; exact List.filter_sublist

theorem map_sublist_flatMap {α β} (f : α → β) (g : α → List β) :
    ∀ l : List α, (l.map f).Sublist (l.flatMap fun x ↦ f x :: g x)
  | [] => List.nil_sublist _
  | a :: l => by
    simp only [List.map_cons, List.flatMap_cons, List.cons_append]
    exact (map_sublist_flatMap f g l).trans (List.sublist_append_right _ _) |>.cons_cons _

/-- The computed interface has distinct names, if the run's names are. -/
theorem iface_names_nodup {inp : Input P} (h : (names inp.pool).Nodup) :
    ((inp.withCone nh).iface.map (·.name)).Nodup := by
  have h1 : (inp.pool.map (·.name)).Nodup :=
    List.Nodup.sublist (map_sublist_flatMap (fun x : Entry σ ↦ x.name) (fun x ↦ x.aux) _) (by simpa [names, Entry.names] using h)
  exact ((h1.sublist ((cone_sublist _ _).map _)).perm
    ((List.mergeSort_perm _ _).map _).symm)

/-- The computed interface of a public run is in strictly increasing name-hash order, if
the run's names are distinct and no two names hash alike (A5). -/
theorem iface_sorted (hH : Function.Injective nh.name) {inp : Input P}
    (h : (names inp.pool).Nodup) (hpub : inp.isPublic = true) :
    (inp.withCone nh).iface.Pairwise (nh.name ·.name < nh.name ·.name) := by
  have hs : (inp.withCone nh).iface.Pairwise
      fun a b ↦ decide (nh.name a.name ≤ nh.name b.name) = true := by
    simp only [Input.withCone, Input.leafKey, hpub, ↓reduceIte]
    exact List.pairwise_mergeSort (fun _ _ _ h1 h2 ↦ by simp_all; exact le_trans h1 h2)
      (fun a b ↦ by simpa using le_total _ _) _
  have hn := List.pairwise_map.1 (iface_names_nodup (nh := nh) h)
  exact (hs.and hn).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne (by simpa using h1) (hH.ne h2)

/-- **The verifier accepts what the guest commits, as far as the receipt goes.** A public
journal that `run` commits, shown with its computed interface, passes `isPublic`,
`selfId` and `allLeaves` for its image. -/
theorem receipt_checks (hH : Function.Injective nh.name) {P : Params σ} {K : Kernels P}
    {w : Msg} {inp : Input P} {J : Journal}
    (hrun : run P K nh w inp = .ok J) (hpub : inp.isPublic = true) (V : Policy) (now : ℕ)
    (L : TrustLists) (sigs : List Msg) :
    ∀ c ∈ [VCheck.isPublic, .selfId, .allLeaves],
      vcheck P nh.name V now L sigs inp.self J (inp.withCone nh).iface c = true := by
  obtain ⟨rfl, hc⟩ := run_sound hrun
  have hnu : (names (inp.withCone nh).pool).Nodup :=
    (List.nodup_append.1 (hc .namesUnique)).2.1
  have hsort := iface_sorted hH (inp := inp) hnu hpub
  intro c hc'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl | rfl
  · simpa [vcheck, out, Input.withCone] using hpub
  · simp [vcheck, out, Input.withCone]
  · simp only [vcheck, decide_eq_true_eq]
    refine ⟨rfl, hsort, ?_⟩
    simp [out, ifaceLeaves, Input.withCone, hpub]

/-! ## The refinement -/

/-- What `verify` works on besides what it receives and the published leaves: the time
`now`, the manifest `L`, and the signature file `sigs` (received as one message,
`sigsMsg sigs`). -/
structure AInput where
  now : ℕ
  L : TrustLists
  sigs : List Msg

/-- **The algorithms refine the protocol**, under A6: the image `image` (runs of a good
image are runs of `guest`: `image_refines`) and `verify` (it accepts only what `VAccepts`
accepts: `verify_sound`) refine layer 2's `margin`. `verify` admits a receipt if every
check but `allLeaves` passes, and then accepts it shown the run's interface
(`receipt_checks`, which needs the hash of names injective, A5). So layer 1's goal holds
for them. -/
noncomputable def implementation (X : Setting σ) (K : Kernels X.P) (nh : NameHash σ)
    (hH : Function.Injective nh.name) (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) :
    Refinement (image X.P K nh X.Good) X.Good X.KP X.Ap (kernels X.P) AInput :=
  (margin X lists).restrict (·.withCone nh) (fun a ↦ a.L)
    (fun a stmts m i J ↦ m = sigsMsg a.sigs ∧ ∃ shown, stmts = shownStmts X.P J.env shown ∧
      verify X.P nh.name X.V a.now a.L a.sigs i J shown = none)
    (fun _ _ _ _ h ↦ image_refines h)
    (fun _ _ _ _ _ ⟨hm, shown, hs, h⟩ ↦ ⟨shown, hs, hm ▸ verify_sound h⟩)
    (fun _ ↦ rfl)
    (fun a m i J ↦ m = sigsMsg a.sigs ∧ X.GoodEnv J.env ∧
      ∀ c, c ≠ .allLeaves → vcheck X.P nh.name X.V a.now a.L a.sigs i J [] c = true)
    (fun {a m i w inp J} hG hr hadm ↦ by
      obtain ⟨J', hrun, hj⟩ := hr.2 hG
      obtain rfl : J = J' := by injection hj
      obtain ⟨hm, hge, hadm⟩ := hadm
      have hJ := (run_sound hrun).1
      have hp : (inp.withCone nh).isPublic = true := by
        have := hadm .isPublic (by decide)
        simpa [vcheck, hJ, out] using this
      have hs : J.self = i := by simpa [vcheck] using hadm .selfId (by decide)
      have hs' : inp.self = i := by rw [← hs, hJ]; rfl
      refine ⟨hm, (inp.withCone nh).iface, by rw [hJ] at hs hge ⊢; exact claims_out hp hs hge, ?_⟩
      refine List.find?_eq_none.2 fun c _ ↦ ?_
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false]
      by_cases hne : c = .allLeaves
      · subst hne
        rw [← hs']
        exact receipt_checks hH hrun hp _ _ _ _ _ (by simp)
      · have := hadm c hne
        cases c <;> first | exact absurd rfl hne | exact this)

end MarginModel.Algorithms
