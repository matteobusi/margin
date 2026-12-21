/-
# Algorithms: the guest

Layer 3 of the model. `Spec/Guest.lean` (layer 2) says what a run of Margin's image may
commit (`guest`: an input passing every `Check`). Here is the run as a function: the
steps it takes on its input, and the journal it commits or the first check that fails.

What differs from layer 2:
* the guest **computes the interface**, the cone of the exports (`cone`), instead of
  being given one; that it is in the cone and closed (`ifaceCone`, `coneClosed`) then
  holds by construction, so they are not run;
* `exportsIn` checks only that the exports are the module's names: they are in the cone
  by construction;
* the kernels are programs (`Kernels`), sound for `Params.Accepts`;
* checks over prefixes ("each entry mentions only earlier names") are a pass over the
  list (`allPrefix`).

Results:
* `run_sound`: whatever `run` commits, layer 2's guest may commit;
* `implementation`: so the image and `verify` refine layer 2's refinement `margin`
  (`Refinement.restrict`), and layer 1's soundness and zero knowledge hold for them;
  so do `ShownTrue` (`system_true`, as `Properties.published_true`) and `Accepted`
  (`system_sound`, as `Properties.verifier_sound`);
* `run_complete`: an honest input, one that passes layer 2's checks with its kernels
  accepting, is committed (the cone needs no check from the prover).
-/
module

public import MarginModel.Concrete.Algorithms.Verifier

@[expose] public section

namespace MarginModel.Algorithms

open MarginModel StrandsLean

variable {σ : Syntax} {P : Params σ} {nh : σ.Name → Hash}

/-! ## Two passes over lists -/

/-- Whether `f A e` holds for each entry `e` of a list and the entries `A` before it. -/
def allPrefix {α} (f : List α → α → Bool) : List α → Bool := go []
where
  go (A : List α) : List α → Bool
    | [] => true
    | e :: B => f A e && go (A ++ [e]) B

/-- One step of the cone: the entries of `E` that define a root, or a name that an entry
of `C` mentions. -/
def coneStep (E : List (Entry σ)) (roots : List σ.Name) (C : List (Entry σ)) : List (Entry σ) :=
  E.filter fun x ↦ x.names.any fun n ↦ n ∈ roots ∨ C.any (n ∈ ·.refs)

/-- The cone of `roots` in `E`: `coneStep` from nothing, until it stops growing (after at
most `E.length` steps). -/
def cone (E : List (Entry σ)) (roots : List σ.Name) : List (Entry σ) :=
  (coneStep E roots)^[E.length] []

/-- The input with the interface the guest computes: the cone of the exports, sorted by
name hash, as the verifier requires. -/
def _root_.MarginModel.Input.withCone (inp : Input P) (nh : σ.Name → Hash) : Input P :=
  { inp with iface := (cone inp.pool inp.exports).mergeSort fun a b ↦ nh a.name ≤ nh b.name }

/-! ## The guest -/

/-- The kernels as programs: `check k ctx user` runs kernel `k` on the module `user` after
the context `ctx`. It accepts only what `Params.Accepts` says the kernel accepts. -/
structure Kernels (P : Params σ) where
  check : Kernel → List (Entry σ) → List (Decl σ) → Bool
  sound : ∀ {k ctx user}, check k ctx user = true → P.Accepts k ctx user

/-- One step: whether check `c` passes, on witness `w` and input `inp` (whose interface
is already computed). -/
def gcheck (P : Params σ) (K : Kernels P) (w : Msg) (inp : Input P) : Check → Bool
  -- 1. The environment openings: safe, on `env_root`; each mentions only earlier names.
  | .envOpened => inp.envOpened.all fun d ↦ d.safe && d.names.all fun n ↦ P.envDecl inp.env n = some d
  | .envClosed => allPrefix (fun A e ↦ e.refs.all fun n ↦ n ∈ e.names ∨ n ∈ names A)
      (inp.envOpened.map inp.envEntry)
  -- 2. The dependencies: receipts of image `self`, same environment, private. Each
  -- opening is on the root of each of its sources, and mentions only environment names,
  -- its own, or those of earlier openings from the same source. Each dependency is used.
  | .depReceipts => inp.deps.all fun d ↦ Msg.zk inp.self (.jr d) ⊏ w
  | .depsSameImage => inp.deps.all fun d ↦ d.self = inp.self
  | .depsSameEnv => inp.deps.all fun d ↦ d.env = inp.env
  | .depsPrivate => inp.deps.all fun d ↦ !d.isPublic
  | .openedOnRoot => inp.opened.all fun o ↦ o.sources ≠ [] ∧ o.sources.all fun s ↦
      s.dep ∈ inp.deps ∧ P.C.verify s.dep.iface (.priv s.salt o.entry) s.proof
  | .openedClosed => allPrefix (fun A o ↦ o.sources.all fun s ↦ o.entry.refs.all fun n ↦
      n ∈ inp.envNames ∨ n ∈ o.entry.names ∨
        ∃ o' ∈ A, s.dep ∈ o'.sources.map (·.dep) ∧ n ∈ o'.entry.names) inp.opened
  | .depsUsed => inp.deps.all fun d ↦ inp.opened.any fun o ↦ d ∈ o.sources.map (·.dep)
  -- 3. The module's names: absent from the environment, not built in, all distinct.
  | .fresh => inp.user.all fun d ↦ d.names.all fun n ↦ P.envDecl inp.env n = none
  | .notReserved => inp.user.all fun d ↦ d.names.all fun n ↦ n ∉ P.builtinNames
  | .namesUnique => (inp.envNames ++ inp.names).Nodup
  -- 4. Nothing assumed, everything safe. 5. Every chosen kernel accepts.
  | .userKinds => inp.user.all fun d ↦ !d.isAxiom && d.safe
  | .kernelsAccept => inp.kernels.all fun k ↦ K.check k inp.context inp.user
  -- 6. Each declaration records its axioms, all allowed (with names resolved over the
  -- whole module, as layer 2; the spec resolves over earlier declarations only). A name
  -- that resolves to nothing refuses the run: defence in depth, since sound kernels
  -- (A6) already refuse such a declaration.
  | .axiomsOK => inp.user.all fun d ↦
      let M := resolve (inp.context ++ inp.user.map meaning)
      let A := axiomsOf M d
      A ⊆ d.axioms ∧ d.axioms ⊆ P.Ax ∧ d.axioms ⊆ A ∧ d.refs.all fun n ↦ (M n).isSome
  -- 7. The exports are the module's names; the interface mentions, outside the run, only
  -- environment names. (The interface is their cone: `ifaceCone` and `coneClosed` hold by
  -- construction, `cone_ok`.)
  | .exportsIn => inp.exports.all fun n ↦ inp.user.any fun d ↦ n ∈ d.names
  | .ifaceCone | .coneClosed => true
  | .coneEnv => inp.iface.all fun x ↦ x.refs.all fun n ↦
      n ∉ inp.names → P.envDecl inp.env n ≠ none
  -- 8. Some kernel accepted every run of the tree.
  | .kernelsNonempty => (out P inp).kernels ≠ []
  -- 9. The approvals where the owner changes.
  | .depApprovals => inp.deps.all fun d ↦
      d.owner ≠ inp.owner → Msg.sig d.owner (approval .cite d) ⊏ w
  | .finalApproval => inp.isPublic → Msg.sig inp.owner (approval .publish (out P inp)) ⊏ w

/-- The checks the guest runs, in order. -/
def gchecks : List Check :=
  [.envOpened, .envClosed, .depReceipts, .depsSameImage, .depsSameEnv, .depsPrivate,
    .openedOnRoot, .openedClosed, .depsUsed, .fresh, .notReserved, .namesUnique, .userKinds,
    .kernelsAccept, .axiomsOK, .exportsIn, .coneEnv, .kernelsNonempty, .depApprovals,
    .finalApproval]

/-- **The guest**: compute the interface, run the checks, and commit the journal, or stop
at the first check that fails. -/
def run (P : Params σ) (K : Kernels P) (nh : σ.Name → Hash) (w : Msg) (inp : Input P) : Except Check Journal :=
  match gchecks.find? fun c ↦ !gcheck P K w (inp.withCone nh) c with
  | some c => .error c
  | none => .ok (out P (inp.withCone nh))

/-- Margin's image as the algorithm: an image in `Good`, on input `inp`, commits only
what `run` commits. -/
def image (P : Params σ) (K : Kernels P) (nh : σ.Name → Hash) (Good : Image → Prop) :
    Guest (Input P) where
  Run i w inp j := Plain j ∧ (Good i → ∃ J, run P K nh w inp = .ok J ∧ j = .jr J)
  run_plain h := h.1

/-! ## The passes are right -/

theorem allPrefix_go {α} (f : List α → α → Bool) : ∀ (E A : List α),
    allPrefix.go f A E = true ↔ ∀ A' e B, E = A' ++ e :: B → f (A ++ A') e = true
  | [], A => by simp [allPrefix.go]
  | e :: E, A => by
    simp only [allPrefix.go, Bool.and_eq_true, allPrefix_go f E]
    constructor
    · rintro ⟨h1, h2⟩ (_ | ⟨a, A'⟩) e' B h
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h; simpa using h1
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h; simpa using h2 A' e' B rfl
    · intro h
      exact ⟨by simpa using h [] e E rfl,
        fun A' e' B hE ↦ by simpa using h (e :: A') e' B (by simp [hE])⟩

theorem allPrefix_iff {α} {f : List α → α → Bool} {E : List α} :
    allPrefix f E = true ↔ ∀ A e B, E = A ++ e :: B → f A e = true := by
  simp [allPrefix, allPrefix_go]

theorem coneStep_mono {E : List (Entry σ)} {roots : List σ.Name} {C C' : List (Entry σ)}
    (h : C ⊆ C') : (coneStep E roots C).Sublist (coneStep E roots C') := by
  apply List.monotone_filter_right
  intro x hx
  simp only [List.any_eq_true, decide_eq_true_eq] at hx ⊢
  obtain ⟨n, hn, hr | ⟨y, hy, hny⟩⟩ := hx
  · exact ⟨n, hn, .inl hr⟩
  · exact ⟨n, hn, .inr ⟨y, h hy, hny⟩⟩

/-- An iteration from `[]` that only grows, and is bounded by `N`, is stable after `N`
steps. -/
theorem iterate_stable {α} (f : List α → List α) (N : ℕ)
    (mono : ∀ C C', C ⊆ C' → (f C).Sublist (f C')) (bound : ∀ C, (f C).length ≤ N) :
    f (f^[N] []) = f^[N] [] := by
  have grow : ∀ k, (f^[k] []).Sublist (f^[k + 1] []) := by
    intro k
    induction k with
    | zero => exact List.nil_sublist _
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (n := k + 1)]
      exact mono _ _ ih.subset
  have key : ∀ k, f^[k + 1] [] = f^[k] [] ∨ k + 1 ≤ (f^[k + 1] []).length := by
    intro k
    induction k with
    | zero =>
      rcases Nat.eq_zero_or_pos (f []).length with h | h
      · exact .inl (List.eq_nil_of_length_eq_zero h)
      · exact .inr h
    | succ k ih =>
      rcases ih with h | h
      · left
        calc f^[k + 2] [] = f (f^[k + 1] []) := Function.iterate_succ_apply' ..
          _ = f (f^[k] []) := by rw [h]
          _ = f^[k + 1] [] := (Function.iterate_succ_apply' ..).symm
      · by_cases he : (f^[k + 1 + 1] []).length = (f^[k + 1] []).length
        · exact .inl ((grow (k + 1)).eq_of_length he.symm).symm
        · exact .inr (by have := (grow (k + 1)).length_le; omega)
  rcases key N with h | h
  · rwa [Function.iterate_succ_apply'] at h
  · have := bound (f^[N] [])
    rw [Function.iterate_succ_apply'] at h
    omega

/-- The cone is a fixed point of `coneStep`. -/
theorem cone_fix (E : List (Entry σ)) (roots : List σ.Name) :
    coneStep E roots (cone E roots) = cone E roots :=
  iterate_stable _ _ (fun _ _ h ↦ coneStep_mono h) (fun _ ↦ List.length_filter_le _ _)

/-- Every entry of the cone is in the cone. -/
theorem cone_inCone {E : List (Entry σ)} {roots : List σ.Name} :
    ∀ k, ∀ x ∈ (coneStep E roots)^[k] [], InCone E roots x
  | 0, _, h => by cases h
  | k + 1, x, h => by
    rw [Function.iterate_succ_apply'] at h
    simp only [coneStep, List.mem_filter, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨hx, n, hn, hr | ⟨y, hy, hny⟩⟩ := h
    · exact .root hx ⟨n, hn, hr⟩
    · exact .step (cone_inCone k y hy) hx ⟨n, hn, hny⟩

/-- An entry of `E` that defines a root, or a name that a cone entry mentions, is in the
cone. -/
theorem mem_cone {E : List (Entry σ)} {roots : List σ.Name} {x : Entry σ} (hx : x ∈ E)
    (h : ∃ n ∈ x.names, n ∈ roots ∨ ∃ y ∈ cone E roots, n ∈ y.refs) : x ∈ cone E roots := by
  rw [← cone_fix]
  simp only [coneStep, List.mem_filter, List.any_eq_true, decide_eq_true_eq]
  exact ⟨hx, h⟩

/-- **The computed interface passes `exportsIn`, `ifaceCone` and `coneClosed`** once the
exports are the module's names. -/
theorem cone_ok {P : Params σ} {w : Msg} {inp : Input P}
    (hex : ∀ n ∈ inp.exports, ∃ d ∈ inp.user, n ∈ d.names) :
    Check.exportsIn.holds P w (inp.withCone nh) ∧ Check.ifaceCone.holds P w (inp.withCone nh) ∧
      Check.coneClosed.holds P w (inp.withCone nh) := by
  simp only [Check.holds, Input.withCone, List.mem_mergeSort]
  refine ⟨fun n hn ↦ ?_, fun x hx ↦ cone_inCone _ x hx, fun x hx n hn hin ↦ ?_⟩
  · obtain ⟨d, hd, hnd⟩ := hex n hn
    refine ⟨⟨d, hd, hnd⟩, meaning d, mem_cone ?_ ⟨n, hnd, .inl hn⟩, hnd⟩
    exact List.mem_append_right _ (List.mem_map_of_mem hd)
  · obtain ⟨y, hy, hny⟩ := List.mem_flatMap.1 hin
    exact ⟨y, mem_cone hy ⟨n, hny, .inr ⟨x, hx, hn⟩⟩, hny⟩

/-! ## Refinement -/

theorem mem_gchecks {c : Check} (h : c ∉ [Check.ifaceCone, .coneClosed]) : c ∈ gchecks := by
  cases c <;> simp_all [gchecks]

/-- Each step decides its check of layer 2 (the kernels: soundly). -/
theorem gcheck_iff {P : Params σ} {K : Kernels P} {w : Msg} {inp : Input P} {c : Check}
    (hc : c ∉ [Check.kernelsAccept, .ifaceCone, .coneClosed, .exportsIn]) :
    gcheck P K w inp c = true ↔ c.holds P w inp := by
  cases c <;> simp_all [gcheck, Check.holds, allPrefix_iff, InOrder, Input.openedClosed,
    List.subset_def, imp_iff_not_or]

theorem gcheck_kernels {P : Params σ} {K : Kernels P} {w : Msg} {inp : Input P}
    (h : gcheck P K w inp .kernelsAccept = true) : Check.kernelsAccept.holds P w inp := by
  simp only [gcheck, List.all_eq_true] at h
  exact fun k hk ↦ K.sound (h k hk)

/-- **Refinement**: what `run` commits, layer 2's guest may commit: the journal of an
input that passes every check. -/
theorem run_sound {P : Params σ} {K : Kernels P} {w : Msg} {inp : Input P} {J : Journal}
    (h : run P K nh w inp = .ok J) : J = out P (inp.withCone nh) ∧ ∀ c : Check, c.holds P w (inp.withCone nh) := by
  unfold run at h
  split at h
  · cases h
  · rename_i hn
    cases h
    have pass : ∀ c ∈ gchecks, gcheck P K w (inp.withCone nh) c = true := fun c hc ↦ by
      simpa using List.find?_eq_none.1 hn c hc
    have hex : ∀ n ∈ inp.exports, ∃ d ∈ inp.user, n ∈ d.names := by
      simpa [gcheck, Input.withCone] using pass .exportsIn (by simp [gchecks])
    obtain ⟨h1, h2, h3⟩ := cone_ok (P := P) (w := w) hex
    refine ⟨rfl, fun c ↦ ?_⟩
    by_cases hc : c ∈ [Check.kernelsAccept, .ifaceCone, .coneClosed, .exportsIn]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact gcheck_kernels (pass _ (by simp [gchecks]))
      · exact h2
      · exact h3
      · exact h1
    · exact (gcheck_iff hc).1 (pass c (mem_gchecks fun h ↦ hc (by simp_all)))

/-- The image refines layer 2's: every run of it is a run of `guest P Good`, on the input
with the interface it computes. -/
theorem image_refines {P : Params σ} {K : Kernels P} {Good : Image → Prop} {i : Image} {w : Msg}
    {inp : Input P} {j : Msg} (h : (image P K nh Good).Run i w inp j) :
    (guest P Good).Run i w (inp.withCone nh) j := by
  refine ⟨h.1, fun hi ↦ ?_⟩
  obtain ⟨J, hr, rfl⟩ := h.2 hi
  obtain ⟨rfl, hc⟩ := run_sound hr
  exact ⟨rfl, fun c _ ↦ hc c⟩

/-- What `verify` works on besides what it receives and the published leaves: the time
`now`, the manifest `L`, and the signature file `sigs` (received as one message,
`sigsMsg sigs`). -/
structure AInput where
  now : ℕ
  L : TrustLists
  sigs : List Msg

/-- **The algorithms refine the protocol**, under A4: the image `image` (runs of a good
image are runs of `guest`: `image_refines`) and `verify` (it accepts only what `VAccepts`
accepts: `verify_sound`) refine layer 2's `margin`. So layer 1's soundness and zero
knowledge hold for them. -/
noncomputable def implementation (X : Setting σ) (K : Kernels X.P) (nh : σ.Name → Hash)
    (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) :
    Refinement (image X.P K nh X.Good) X.Good X.KP X.Ap (kernels X.P) AInput :=
  (margin X lists).restrict (·.withCone nh) (fun a ↦ a.L)
    (fun a stmts m i J ↦ m = sigsMsg a.sigs ∧ ∃ shown, stmts = shownStmts X.P J.env shown ∧
      verify X.P nh X.V a.now a.L a.sigs i J shown = none)
    (fun _ _ _ _ h ↦ image_refines h)
    (fun _ _ _ _ _ ⟨hm, shown, hs, h⟩ ↦ ⟨shown, hs, hm ▸ verify_sound h⟩)

/-- Inputs of the same shape keep it once the guest computes their interface: so, for
the implementation, inputs that differ only in proofs commit the same journal. -/
theorem withCone_sameShape {inp inp' : Input P} (h : SameShape inp inp') :
    SameShape (inp.withCone nh) (inp'.withCone nh) := by
  have hp : inp.pool = inp'.pool := by
    have h1 := congrArg Input.opened h.1
    simp only at h1
    have h2 : inp.user.map meaning = inp'.user.map meaning := by
      have := congrArg (List.map Prod.fst) h.2
      simpa [List.map_map, Function.comp_def, Decl.shape] using this
    simp only [Input.pool, h1, h2]
  have he : inp.exports = inp'.exports := by
    have := congrArg Input.exports h.1
    simpa using this
  refine ⟨?_, h.2⟩
  have := h.1
  simp only [Input.withCone, hp, he] at this ⊢
  rw [Input.mk.injEq] at this ⊢
  simp_all

/-- **The system is sound**: if Margin's images run `run` and a verifier running `verify`
accepts, every property of `Properties.verifier_sound` holds. -/
theorem system_sound (X : Setting σ) (K : Kernels X.P) {B : Bundle Strand}
    (hE : Execution (image X.P K nh X.Good) X.Good X.KP X.Ap B)
    (lists : TrustedLists X.KP X.Ap X.Good X.GoodEnv X.V) (now : ℕ) (L : TrustLists)
    (sigs : List Msg) (i : Image) (J : Journal) (shown : List (Entry σ))
    (received : Received B (sigsMsg sigs) i J) (h : verify X.P nh X.V now L sigs i J shown = none) :
    Accepted X i J shown :=
  Properties.verifier_sound X (hE.mono fun _ _ _ _ h ↦ image_refines h) lists L _ i J shown
    received (verify_sound h)

/-- **Published theorems are true** when Margin's images run `run` and the verifier runs
`verify`, under the assumptions of `Properties.published_true`. -/
theorem system_true (X : Setting σ) (K : Kernels X.P) {B : Bundle Strand}
    (hE : Execution (image X.P K nh X.Good) X.Good X.KP X.Ap B) (now : ℕ) (L : TrustLists)
    (sigs : List Msg) (i : Image) (J : Journal) (shown : List (Entry σ))
    (received : Received B (sigsMsg sigs) i J) (h : verify X.P nh X.V now L sigs i J shown = none) :
    ShownTrue X J shown :=
  shown_true X (hE.mono fun _ _ _ _ h ↦ image_refines h) received (verify_sound h)

/-- **The journal does not depend on proofs.** Two inputs whose module declarations mean the
same (`meaning` drops a theorem's proof) commit the same journal: the interface, its
leaves and its root are made of entries. (What leaves a run: the journal, and openings
of its leaves, which show entries and leaf salts.) -/
theorem journal_proof_free (P : Params σ) (inp : Input P) (user' : List (Decl σ))
    (h : user'.map meaning = inp.user.map meaning) :
    out P (({ inp with user := user' } : Input P).withCone nh) = out P (inp.withCone nh) := by
  have hp : ({ inp with user := user' } : Input P).pool = inp.pool := by
    simp only [Input.pool, h]
  unfold Input.withCone
  rw [hp]
  rfl

/-! ## Completeness -/

/-- **Honest inputs are committed.** If an input passes layer 2's checks with the
computed interface (the cone checks hold by construction and need not be shown), and its
chosen kernels accept its module, `run` commits its journal. -/
theorem run_complete {P : Params σ} {K : Kernels P} {w : Msg} {inp : Input P}
    (hk : ∀ k ∈ inp.kernels, K.check k inp.context inp.user = true)
    (hc : ∀ c : Check, c ∉ [Check.kernelsAccept, .ifaceCone, .coneClosed] →
      c.holds P w (inp.withCone nh)) :
    run P K nh w inp = .ok (out P (inp.withCone nh)) := by
  have pass : ∀ c ∈ gchecks, gcheck P K w (inp.withCone nh) c = true := by
    intro c _
    by_cases h1 : c = .kernelsAccept
    · subst h1; simp only [gcheck, List.all_eq_true]; exact hk
    by_cases h2 : c = .exportsIn
    · subst h2
      have := hc .exportsIn (by simp)
      simp only [gcheck, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
      exact fun n hn ↦ (this n hn).1
    by_cases h3 : c ∈ [Check.ifaceCone, .coneClosed]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl <;> rfl
    exact (gcheck_iff (by simp_all)).2 (hc c (by simp_all))
  unfold run
  rw [List.find?_eq_none.2 fun c hc ↦ by simp [pass c hc]]

end MarginModel.Algorithms
