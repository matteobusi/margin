/-
What Margin's image checks (steps 1–8 of `docs/protocol.md`), and what follows for every
receipt of that image: the tree theorem.
-/
import MarginModel.Basic

namespace MarginModel

open StrandsLean Node Bundle

/-- The parameters of the model.

* `Accepts k e deps user`: kernel `k` accepts the declarations `user` over the
  environment with root `e` and the interfaces of the dependency journals `deps`.
  Kernel soundness is not part of the guarantee: this stays abstract.
* `AxOK d`: no forbidden constant in `d`, and its axioms follow the policy.
* `H`: the hash of interface trees (A2). -/
structure Params where
  Accepts : ℕ → ℕ → List Journal → List Decl → Prop
  AxOK : Decl → Prop
  H : HashFn

/-- The private input of a run. -/
structure Input where
  env : ℕ
  user : List Decl
  kernels : List ℕ
  deps : List Journal
  owner : ℕ
  module : ℕ
  isPublic : Bool

/-- The `uses` that dependency `d` contributes to a run of `owner`: `d` itself if its owner
differs, and everything `d` uses. -/
def usesOf (owner : ℕ) (d : Journal) : List (ℕ × ℕ × ℕ) :=
  (if d.owner = owner then [] else [(d.iface, d.module, d.owner)]) ++ d.uses

/-- The journal that the run of image `i` on input `inp` commits (steps 6 and 8). -/
def out (P : Params) (i : ℕ) (inp : Input) : Journal where
  self := i
  kernels := inp.kernels.filter fun k ↦ inp.deps.all fun d ↦ decide (k ∈ d.kernels)
  env := inp.env
  owner := inp.owner
  uses := inp.deps.flatMap (usesOf inp.owner)
  module := inp.module
  isPublic := inp.isPublic
  iface := P.H.root (Tree.ofList (inp.user.map (entryOf inp.isPublic)))

/-- The checks of Margin's image `i` on witness `w`, committing `J`:

1–2. each dependency is a receipt of the same image, over the same environment, and
     private, and its receipt is in the witness;
3.   each chosen kernel accepts the module;
4.   no forbidden constants; axiom policy;
6, 8. the journal is computed from the input;
7.   approvals where the owner changes: a dependency of another owner carries that owner's
     signature; a public (final) run carries its own owner's signature. -/
def Spec (P : Params) (i : ℕ) (w : Msg) (J : Journal) : Prop :=
  ∃ inp : Input, J = out P i inp ∧
    (∀ d ∈ inp.deps, d.self = i ∧ d.env = inp.env ∧ d.isPublic = false ∧
      Msg.zk i (.jr d) ⊏ w) ∧
    (∀ k ∈ inp.kernels, P.Accepts k inp.env inp.deps inp.user) ∧
    (∀ d ∈ inp.user, P.AxOK d) ∧
    (∀ d ∈ inp.deps, d.owner ≠ inp.owner → Msg.sig d.owner (.jr d) ⊏ w) ∧
    (inp.isPublic = true → Msg.sig inp.owner (.jr J) ⊏ w)

/-- The guest relation: any image commits bytes; an image in `Good` (a build of Margin's
guest) commits only what `Spec` allows. -/
def guest (P : Params) (Good : ℕ → Prop) : Guest where
  Run i w j := Plain j ∧ (Good i → ∃ J, j = .jr J ∧ Spec P i w J)
  run_plain h := h.1

/-- The tree behind a journal `J` of image `i`. Every run in it passed the checks; every
kernel in `Ks` accepted every run; every dependency of another owner is listed in `U` and,
if its owner is uncompromised, was approved by it. -/
inductive TreeOK (P : Params) (i : ℕ) (KP : ℕ → Prop) (Ap : ℕ → Msg → Prop)
    (Ks : List ℕ) (U : List (ℕ × ℕ × ℕ)) : Journal → Prop
  | mk (inp : Input) :
      (∀ d ∈ inp.deps, d.self = i ∧ d.env = inp.env ∧ d.isPublic = false) →
      (∀ k ∈ Ks, P.Accepts k inp.env inp.deps inp.user) →
      (∀ d ∈ inp.user, P.AxOK d) →
      (∀ d ∈ inp.deps, d.owner ≠ inp.owner →
        (d.iface, d.module, d.owner) ∈ U ∧ (¬ KP d.owner → Ap d.owner (.jr d))) →
      (∀ d ∈ inp.deps, TreeOK P i KP Ap Ks U d) →
      TreeOK P i KP Ap Ks U (out P i inp)

variable {P : Params} {Good : ℕ → Prop} {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop} {i : ℕ}

theorem mem_out_kernels {inp : Input} {k : ℕ} (h : k ∈ (out P i inp).kernels) :
    k ∈ inp.kernels ∧ ∀ d ∈ inp.deps, k ∈ d.kernels := by
  simpa [out, List.mem_filter] using h

theorem usesOf_sub_out {inp : Input} {d : Journal} (hd : d ∈ inp.deps) :
    usesOf inp.owner d ⊆ (out P i inp).uses := fun u hu ↦ by
  simp only [out, List.mem_flatMap]; exact ⟨d, hd, hu⟩

/-- **The tree theorem.** A valid journal of a good image has a tree in which every kernel
it lists accepted every run, and every module of another owner is listed in `uses` and
approved by its owner. -/
theorem tree_ok (hG : Good i) {j : Msg} (hv : Valid (guest P Good) KP Ap i j) :
    ∀ J, j = .jr J → ∀ Ks U, Ks ⊆ J.kernels → J.uses ⊆ U → TreeOK P i KP Ap Ks U J := by
  induction hv with
  | mk w j hr hsig _ ih =>
    intro J hj Ks U hK hU
    obtain ⟨J', hJ', inp, rfl, hd, hk, hax, happ, -⟩ := hr.2 hG
    subst hj
    cases hJ'
    refine .mk inp (fun d h ↦ ⟨(hd d h).1, (hd d h).2.1, (hd d h).2.2.1⟩)
      (fun k h ↦ hk k (mem_out_kernels (hK h)).1) hax (fun d h hne ↦ ⟨?_, ?_⟩) ?_
    · exact hU (usesOf_sub_out h (by simp [usesOf, hne]))
    · exact fun ha ↦ hsig _ _ (happ d h hne) ha
    · intro d h
      exact ih (.jr d) (hd d h).2.2.2 d rfl Ks U
        (fun k hk' ↦ (mem_out_kernels (hK hk')).2 d h)
        (fun u hu ↦ hU (usesOf_sub_out h (by simp [usesOf, hu])))

/-- **Final approval.** The owner of a valid public journal approved it. -/
theorem final_approved (hG : Good i) {J : Journal} (hv : Valid (guest P Good) KP Ap i (.jr J))
    (hpub : J.isPublic = true) (ha : ¬ KP J.owner) : Ap J.owner (.jr J) := by
  cases hv with
  | mk w _ hr hsig _ =>
    obtain ⟨J', hJ', inp, rfl, -, -, -, -, hfin⟩ := hr.2 hG
    cases hJ'
    exact hsig _ _ (hfin hpub) ha

/-- For a receipt in a bundle: the tree theorem, with the kernels and `uses` of the
journal, and the final approval. -/
theorem receipt_tree {B : Bundle Strand} (hB : IsBundle B)
    (hS : BundleInSS B (Space (guest P Good) KP Ap)) (hG : Good i) {J : Journal}
    {n : Node Strand} (hn : n ∈ B) (hj : Msg.zk i (.jr J) ⊏ unsTerm n) :
    TreeOK P i KP Ap J.kernels J.uses J ∧
      (J.isPublic = true → ¬ KP J.owner → Ap J.owner (.jr J)) := by
  have hv := receipt_valid hB hS i n hn _ hj
  exact ⟨tree_ok hG hv J rfl _ _ (fun _ h ↦ h) (fun _ h ↦ h),
    fun hp ha ↦ final_approved hG hv hp ha⟩

end MarginModel
