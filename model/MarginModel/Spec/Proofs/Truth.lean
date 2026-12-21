/- Proofs: what statements say, and why every declaration of a good tree holds. -/
module

public import MarginModel.Spec.Proofs.Meaning

@[expose] public section

namespace MarginModel

variable {σ : Syntax}

variable {P : Params σ} {S : Semantics σ}

/-- Two readings agree on what `x` depends on if they agree on a set of names `G` that
holds `x`'s names and is closed under the first reading. -/
theorem cone_agree {M M' : σ.Name → Option (Entry σ)} {x : Entry σ} (G : σ.Name → Prop)
    (hbase : ∀ n ∈ x.refs, G n) (hstep : ∀ m y n, G m → M m = some y → n ∈ y.refs → G n)
    (hag : ∀ n, G n → M n = M' n) : ∀ n, DependsOn M x n → M n = M' n := by
  intro n hn
  apply hag
  induction hn with
  | ref n hn => exact hbase n hn
  | step m n y _ hy hn ih => exact hstep m y n ih hy hn

/-! ### How a run reads names in full -/

/-- What a good run gives the proofs below: what the kernels know is well scoped, the run
is over `e`, its environment declarations are `e`'s, and its interface is its
declarations. -/
theorem RunOK.facts {KP : Principal → Prop} {Ap : Principal → Msg → Prop} {i : Image} {e : Hash} {Ks : List Kernel}
    {Sound : Kernel → Prop} (hres : KernelsResolve P Sound) {k : Kernel} (hk : k ∈ Ks) (hks : Sound k)
    {inp : Input P} (h : RunOK P i KP Ap e Ks inp) :
    WellScoped (inp.context ++ inp.user.map meaning) ∧ inp.env = e ∧
      (∀ d ∈ inp.envOpened, ∀ n ∈ d.names, P.envDecl e n = some d) ∧ inp.iface ⊆ inp.pool := by
  cases h with
  | mk _ _ _ he henvd hacc _ _ _ hctx _ _ _ hiface _ _ _ _ =>
    exact ⟨hres k _ _ hks (hacc k hk) hctx, he, henvd, hiface⟩

/-- An opened declaration is one of the run's. -/
theorem opened_pool {inp : Input P} {o : Opening P} (h : o ∈ inp.opened) : o.entry ∈ inp.pool :=
  List.mem_append_left _ (List.mem_map_of_mem h)

/-- The full reading completes the kernels': it adds the bodies of statement-only
environment openings. -/
theorem fullMeaning_completes {inp : Input P} (hws : WellScoped (inp.context ++ inp.user.map meaning))
    (hfr : ∀ x ∈ inp.pool, ∀ n ∈ x.names, P.envDecl inp.env n = none)
    (henvd : ∀ d ∈ inp.envOpened, ∀ n ∈ d.names, P.envDecl inp.env n = some d) :
    Completes inp.kernelMeaning (inp.fullMeaning P) := by
  intro n y hy
  rw [Input.kernelMeaning, scope_eq] at hy
  obtain ⟨hyS, hn⟩ := resolve_mem hy
  rcases List.mem_append.1 hyS with h | h
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    rw [envEntry_names] at hn
    rw [fullMeaning_env hfr henvd (henvd d hd n hn)]
    unfold Input.envEntry
    split
    · exact .inr ⟨_, rfl, rfl⟩
    · exact .inl rfl
  · exact .inl (fullMeaning_pool (scope_nodup hws) h hn)

/-- A safe environment declaration with allowed axioms holds, read in full, if meaning is
local and the environment is correct. -/
theorem env_holds {GoodEnv : Hash → Prop} (hloc : S.Local) (henv : EnvsCorrect P S GoodEnv)
    {inp : Input P} (hfr : ∀ x ∈ inp.pool, ∀ n ∈ x.names, P.envDecl inp.env n = none)
    (henvd : ∀ d ∈ inp.envOpened, ∀ n ∈ d.names, P.envDecl inp.env n = some d)
    (hge : GoodEnv inp.env) {n : σ.Name} {d : Decl σ} (hd : P.envDecl inp.env n = some d)
    (hsafe : d.safe = true) (hax : d.axioms ⊆ P.Ax) : S.Holds (inp.fullMeaning P) (meaning d) := by
  refine hloc _ _ _ ?_ (henv.holds _ n d hge hd hsafe hax)
  refine cone_agree (fun m ↦ P.envDecl inp.env m ≠ none) (henv.closed _ _ _ hge hd) ?_ ?_
  · intro m y n hm hy hn
    obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.1 hm
    simp only [envMeaning, hd', Option.map_some, Option.some.injEq] at hy
    subst hy
    exact henv.closed _ _ _ hge hd' n hn
  · intro m hm
    obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.1 hm
    simp only [envMeaning, hd', Option.map_some, fullMeaning_env hfr henvd hd']

/-! ### Every declaration of a good tree holds -/

/-- **Every declaration of a good run holds**, read in full, if meaning is local, kernel
`k` resolves names and is sound, and the environment is correct. -/
theorem runOK_holds {KP : Principal → Prop} {Ap : Principal → Msg → Prop} {GoodEnv : Hash → Prop}
    {Sound : Kernel → Prop} (hloc : S.Local) (hres : KernelsResolve P Sound)
    (hsound : KernelsSound P S Sound) (henv : EnvsCorrect P S GoodEnv)
    {i : Image} {e : Hash} {Ks : List Kernel} (hge : GoodEnv e) {k : Kernel} (hk : k ∈ Ks) (hks : Sound k)
    {inp : Input P} (h : RunOK P i KP Ap e Ks inp) :
    ∀ x ∈ inp.pool, x.axioms ⊆ P.Ax → S.Holds (inp.fullMeaning P) x := by
  have hfr := h.pool_fresh
  have hnr := h.pool_notReserved
  induction h with
  | mk inp below _ he henvd hacc hax _ _ hctx_ws hclosed hfresh _ _ hrun hopen hes hus ih =>
    subst he
    -- no module declaration is an axiom (K4): its own name would be in its axioms, which
    -- are environment names, but its names are fresh
    have hkinds : ∀ d ∈ inp.user, d.isAxiom = false := by
      intro d hd
      by_contra hA
      rw [Bool.not_eq_false] at hA
      have hmem : d.name ∈ d.axioms := (hax d hd).1 (by simp [axiomsOf, hA])
      exact henv.axioms _ _ hge ((hax d hd).2 hmem) (hfresh d hd d.name (by simp [Decl.names]))
    have hws := hres k _ _ hks (hacc k hk) hctx_ws
    -- the opened declarations hold: each holds in the run of one of its dependencies, and
    -- reads here as there
    have hOpen : ∀ o ∈ inp.opened, o.entry.axioms ⊆ P.Ax →
        S.Holds (inp.fullMeaning P) o.entry := by
      intro o ho hoax
      obtain ⟨hne, hsrc⟩ := hopen o ho
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hod, hf⟩ := hsrc s hs
      set D := s.dep
      set a := below D
      obtain ⟨hwsa, hea, henva, hifacea⟩ := (hrun D hod).facts hres hk hks
      rw [← hea] at henva
      have hfra : ∀ x ∈ a.pool, ∀ n ∈ x.names, P.envDecl a.env n = none := by
        rw [hea]; exact (hrun D hod).pool_fresh
      have hha : S.Holds (a.fullMeaning P) o.entry :=
        ih D hod (hrun D hod).pool_fresh (hrun D hod).pool_notReserved _ (hifacea hf) hoax
      -- an opening from `D` is a declaration of `a`
      have hfromD : ∀ o' ∈ inp.opened, D ∈ o'.sources.map (·.dep) → o'.entry ∈ a.pool := by
        intro o' ho' hD
        obtain ⟨s', hs', hs'D⟩ := List.mem_map.1 hD
        have := ((hopen o' ho').2 s' hs').2
        rw [hs'D] at this
        exact hifacea this
      -- the names reached: environment names, or names this run opens from `D`
      let G (n : σ.Name) : Prop := P.envDecl inp.env n ≠ none ∨
        ∃ o' ∈ inp.opened, D ∈ o'.sources.map (·.dep) ∧ n ∈ o'.entry.names
      have hrefs : ∀ o' ∈ inp.opened, D ∈ o'.sources.map (·.dep) →
          ∀ n ∈ o'.entry.refs, G n := by
        intro o' ho' hD n hn
        obtain ⟨A, B, hAB⟩ := List.append_of_mem ho'
        obtain ⟨s', hs', hs'D⟩ := List.mem_map.1 hD
        rcases hclosed A o' B hAB s' hs' n hn with hE | hn' | ⟨o'', ho'', hD'', hname⟩
        · simp only [Input.envNames, List.mem_flatMap] at hE
          obtain ⟨d, hd, hnd⟩ := hE
          exact .inl (by rw [henvd d hd n hnd]; simp)
        · exact .inr ⟨o', ho', hD, hn'⟩
        · rw [hs'D] at hD''
          exact .inr ⟨o'', by rw [hAB]; simp [ho''], hD'', hname⟩
      have hag : ∀ n, G n → a.fullMeaning P n = inp.fullMeaning P n := by
        rintro n (hn | ⟨o', ho', hD, hn⟩)
        · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hn
          rw [fullMeaning_env hfra henva (by rw [hea]; exact hd), fullMeaning_env hfr henvd hd]
        · rw [fullMeaning_pool (scope_nodup hwsa) (hfromD o' ho' hD) hn,
            fullMeaning_pool (scope_nodup hws) (opened_pool ho') hn]
      refine hloc _ _ _ ?_ hha
      refine cone_agree G (hrefs o ho (List.mem_map_of_mem hs)) ?_ hag
      rintro m y n (hm | ⟨o', ho', hD, hm⟩) hy hn
      · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hm
        rw [fullMeaning_env hfra henva (by rw [hea]; exact hd)] at hy
        cases hy
        exact .inl (henv.closed _ _ _ hge hd n hn)
      · rw [fullMeaning_pool (scope_nodup hwsa) (hfromD o' ho' hD) hm] at hy
        cases hy
        exact hrefs o' ho' hD n hn
    -- the context holds, read in full
    have hctx : ∀ y ∈ inp.context, ∀ y', inp.fullMeaning P y.name = some y' →
        y'.axioms ⊆ P.Ax → S.Holds (inp.fullMeaning P) y' := by
      intro y hy y' hy' hax'
      simp only [Input.context, List.mem_append, List.mem_map] at hy
      rcases hy with ⟨d, hd, rfl⟩ | ⟨o, ho, rfl⟩
      · rw [envEntry_name, fullMeaning_env hfr henvd (henvd d hd d.name (by simp [Decl.names]))]
          at hy'
        cases hy'
        exact env_holds hloc henv hfr henvd hge (henvd d hd d.name (by simp [Decl.names]))
          (hes d hd) hax'
      · rw [fullMeaning_pool (scope_nodup hws) (opened_pool ho) (by simp [Entry.names])] at hy'
        cases hy'
        exact hOpen o ho hax'
    -- built-in names, read in full, are the environment's, which are standard (K3)
    have hstd : BuiltinsStd P (inp.fullMeaning P) := by
      intro n y hy hb
      cases hd : P.envDecl inp.env n with
      | some d =>
        rw [fullMeaning_env hfr henvd hd] at hy
        cases hy
        exact ⟨d, henv.builtins _ _ _ hge hd hb, rfl⟩
      | none =>
        unfold Input.fullMeaning at hy
        split at hy
        · rename_i y' hy'
          cases hy
          obtain ⟨hyS, hn⟩ := resolve_mem hy'
          rcases List.mem_append.1 hyS with h' | h'
          · obtain ⟨d, hd', rfl⟩ := List.mem_map.1 h'
            rw [henvd d hd' n (by simpa using hn)] at hd
            cases hd
          · exact absurd hb (hnr _ h' n hn)
        · simp [envMeaning, hd] at hy
    have huser := hsound k _ _ hks (hacc k hk) hctx_ws _
      (fullMeaning_completes hws hfr henvd) hstd hctx hkinds hus
    intro x hx hax'
    simp only [Input.pool, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨o, ho, rfl⟩ | ⟨d, hd, rfl⟩
    · exact hOpen o ho hax'
    · exact huser d hd (hax d hd).1 (hax d hd).2

end MarginModel
