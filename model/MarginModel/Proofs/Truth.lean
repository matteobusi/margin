/- Proofs: what statements say, and why every declaration of a good tree holds. -/
import MarginModel.Proofs.Meaning

namespace MarginModel

variable {P : Params} {S : Semantics}

/-- Two readings agree on what `x` depends on if they agree on a set of names `G` that
holds `x`'s names and is closed under the first reading. -/
theorem cone_agree {M M' : ℕ → Option Entry} {x : Entry} (G : ℕ → Prop)
    (hbase : ∀ n ∈ x.refs, G n) (hstep : ∀ m y n, G m → M m = some y → n ∈ y.refs → G n)
    (hag : ∀ n, G n → M n = M' n) : ∀ n, DependsOn M x n → M n = M' n := by
  intro n hn
  apply hag
  induction hn with
  | ref n hn => exact hbase n hn
  | step m n y _ hy hn ih => exact hstep m y n ih hy hn

/-! ### How a run reads names -/

/-- What a run knows from the environment, and from its own declarations. -/
def Input.envE (inp : Input) : List Entry := inp.envOpened.map meaning
def Input.poolE (inp : Input) : List Entry := inp.pool.map meaning

theorem kernelMeaning_eq (inp : Input) :
    inp.kernelMeaning = resolve (inp.envE ++ inp.poolE) := by
  funext n; simp only [Input.kernelMeaning, scope_eq, Input.envE, Input.poolE]

theorem names_envE (inp : Input) : names inp.envE = inp.envOpened.map (·.name) := by
  simp [names, Input.envE, List.map_map, Function.comp_def]

/-- What a good run gives the proofs below: its scope is well scoped, its environment
declarations are the environment's, and its interface is its declarations. -/
theorem RunOK.facts {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop} {i e : ℕ} {Ks : List ℕ}
    (hres : KernelsResolve P) (hKs : Ks ≠ []) {inp : Input} (h : RunOK P i KP Ap e Ks inp) :
    WellScoped (inp.envE ++ inp.poolE) ∧ (∀ d ∈ inp.envOpened, P.envDecl e d.name = some d) ∧
      inp.iface ⊆ inp.pool := by
  cases h with
  | mk _ _ _ _ henvd hacc _ _ _ hctx _ _ _ hiface _ _ =>
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hKs
    have := hres k _ _ (hacc k hk) hctx
    rw [scope_eq] at this
    exact ⟨this, henvd, hiface⟩

section run

variable {inp : Input} {e : ℕ} (hws : WellScoped (inp.envE ++ inp.poolE))
  (henvd : ∀ d ∈ inp.envOpened, P.envDecl e d.name = some d)
include hws

/-- An environment name means, to the run, the environment's declaration. -/
theorem kernelMeaning_env (henvd : ∀ d ∈ inp.envOpened, P.envDecl e d.name = some d)
    {n : ℕ} (hn : n ∈ names inp.envE) : inp.kernelMeaning n = envMeaning P e n := by
  rw [names_envE, List.mem_map] at hn
  obtain ⟨d, hd, rfl⟩ := hn
  rw [kernelMeaning_eq, envMeaning, henvd d hd, Option.map_some]
  exact find_name_of_nodup hws.nodup (List.mem_append_left _ (List.mem_map_of_mem hd))

/-- A declaration of the run means, to the run, itself. -/
theorem kernelMeaning_pool {d : Decl} (hp : d ∈ inp.pool) :
    inp.kernelMeaning d.name = some (meaning d) := by
  rw [kernelMeaning_eq]
  exact find_name_of_nodup hws.nodup (List.mem_append_right _ (List.mem_map_of_mem hp))

/-- A name the run reads is an environment name or one of the run's. -/
theorem kernelMeaning_some {n : ℕ} {y : Entry} (h : inp.kernelMeaning n = some y) :
    (y ∈ inp.envE ∧ n ∈ names inp.envE ∧ n ∉ inp.names) ∨ n ∈ inp.names := by
  rw [kernelMeaning_eq] at h
  obtain ⟨hy, rfl⟩ := find_name_mem h
  rcases List.mem_append.1 hy with hy | hy
  · have hn : y.name ∈ names inp.envE := List.mem_map_of_mem hy
    refine .inl ⟨hy, hn, fun hp ↦ ?_⟩
    have := hws.nodup
    rw [names, List.map_append, List.nodup_append] at this
    rw [← names_pool] at hp
    exact this.2.2 _ hn _ hp rfl
  · exact .inr (by rw [← names_pool]; exact List.mem_map_of_mem hy)

/-- What an entry the run reads mentions is in scope. -/
theorem refs_scope {y : Entry} (hy : y ∈ inp.envE ++ inp.poolE) :
    ∀ n ∈ y.refs, n ∈ names inp.envE ∨ n ∈ inp.names := by
  intro n hn
  have := hws.refs_prefix _ [] (by simp) y hy n hn
  rw [names, List.map_append, List.mem_append] at this
  rwa [← names, ← names, Input.poolE, names_pool] at this

/-- What an environment entry mentions is an environment name. -/
theorem refs_env {y : Entry} (hy : y ∈ inp.envE) : ∀ n ∈ y.refs, n ∈ names inp.envE :=
  hws.refs_prefix _ _ rfl y hy

/-- Environment names are closed under the environment's reading. -/
theorem env_closed (henvd : ∀ d ∈ inp.envOpened, P.envDecl e d.name = some d) {m n : ℕ}
    {y : Entry} (hm : m ∈ names inp.envE) (hy : envMeaning P e m = some y) (hn : n ∈ y.refs) :
    n ∈ names inp.envE := by
  rw [← kernelMeaning_env hws henvd hm, kernelMeaning_eq] at hy
  have hyS := (find_name_mem hy).1
  rcases List.mem_append.1 hyS with h | h
  · exact refs_env hws h n hn
  · obtain ⟨hy', hn'⟩ := find_name_mem hy
    have := hws.nodup
    rw [names, List.map_append, List.nodup_append] at this
    exact absurd rfl (this.2.2 _ (hn' ▸ hm) _ (List.mem_map_of_mem h))

end run

/-! ### Every declaration of a good tree holds -/

/-- An opened declaration is one of the run's. -/
theorem opened_pool {inp : Input} {o : Opening} (h : o ∈ inp.opened) : o.decl ∈ inp.pool :=
  List.mem_append_left _ (List.mem_map_of_mem h)

/-- **Every declaration of a good run holds**, read as the run's kernels read it, if
meaning is local, kernels resolve names and are sound, the environment is correct, and
`Ks` is not empty. -/
theorem runOK_holds {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop} {GoodEnv : ℕ → Prop}
    (hloc : S.Local) (hres : KernelsResolve P) (hsound : KernelsSound P S)
    (henv : EnvsCorrect P S GoodEnv)
    {i e : ℕ} {Ks : List ℕ} (hge : GoodEnv e) (hKs : Ks ≠ []) {inp : Input}
    (h : RunOK P i KP Ap e Ks inp) :
    ∀ y ∈ inp.context ++ inp.user.map meaning, y.axioms ⊆ P.Ax → S.Holds inp.kernelMeaning y := by
  have hfr := h.pool_fresh
  have hnr := h.pool_notReserved
  induction h with
  | mk inp below _ _ henvd hacc hax _ _ hctx_ws hclosed hfresh _ hiface hrun hopen ih =>
    have hws : WellScoped (inp.envE ++ inp.poolE) := by
      obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hKs
      have := hres k _ _ (hacc k hk) hctx_ws; rwa [scope_eq] at this
    -- the environment declarations hold
    have hEnv : ∀ d ∈ inp.envOpened, d.axioms ⊆ P.Ax →
        S.Holds inp.kernelMeaning (meaning d) := by
      intro d hd hax
      have hy : meaning d ∈ inp.envE := List.mem_map_of_mem hd
      refine hloc _ _ _ ?_ (henv.1 e d.name d hge (henvd d hd) hax)
      refine cone_agree (· ∈ names inp.envE) (refs_env hws hy)
        (fun m y n hm hy hn ↦ env_closed hws henvd hm hy hn)
        (fun n hn ↦ (kernelMeaning_env hws henvd hn).symm)
    -- the opened declarations hold: each holds in the run of one of its dependencies, and
    -- is read here as there
    have hOpen : ∀ o ∈ inp.opened, o.decl.axioms ⊆ P.Ax →
        S.Holds inp.kernelMeaning (meaning o.decl) := by
      intro o ho hoax
      obtain ⟨hne, hsrc⟩ := hopen o ho
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hod, hf⟩ := hsrc s hs
      set D := s.dep
      set a := below D
      obtain ⟨hwsa, henva, hifacea⟩ := (hrun D hod).facts hres hKs
      have hfra := (hrun D hod).pool_fresh
      have hpa : o.decl ∈ a.pool := hifacea hf
      have hha : S.Holds a.kernelMeaning (meaning o.decl) := by
        refine ih D hod (hrun D hod).pool_fresh (hrun D hod).pool_notReserved _ ?_ hoax
        rw [scope_eq]
        exact List.mem_append_right _ (List.mem_map_of_mem hpa)
      -- the names reached: environment names of both runs, or names `a` declares and
      -- this run opens from `a`
      let G (n : ℕ) : Prop := a.kernelMeaning n = inp.kernelMeaning n ∧
        ((n ∉ a.names ∧ n ∈ names inp.envE) ∨
          (n ∈ a.names ∧ ∃ o' ∈ inp.opened, D ∈ o'.sources.map (·.dep) ∧ o'.decl.name = n))
      have hagree_env : ∀ n, n ∈ names a.envE → n ∈ names inp.envE →
          a.kernelMeaning n = inp.kernelMeaning n := fun n h1 h2 ↦ by
        rw [kernelMeaning_env hwsa henva h1, kernelMeaning_env hws henvd h2]
      -- an opening from `D` is a declaration of `a`
      have hfromD : ∀ o' ∈ inp.opened, D ∈ o'.sources.map (·.dep) → o'.decl ∈ a.pool := by
        intro o' ho' hD
        obtain ⟨s', hs', hs'D⟩ := List.mem_map.1 hD
        have := ((hopen o' ho').2 s' hs').2
        rw [hs'D] at this
        exact hifacea this
      have hrefs : ∀ o' ∈ inp.opened, D ∈ o'.sources.map (·.dep) →
          ∀ n ∈ (meaning o'.decl).refs, G n := by
        intro o' ho' hD n hn
        have hpa' := hfromD o' ho' hD
        obtain ⟨A, B, hAB⟩ := List.append_of_mem ho'
        obtain ⟨s', hs', hs'D⟩ := List.mem_map.1 hD
        have hsame : ∀ o'' ∈ inp.opened, D ∈ o''.sources.map (·.dep) → o''.decl.name = n →
            G n := by
          rintro o'' ho'' hD'' rfl
          refine ⟨?_, .inr ⟨?_, o'', ho'', hD'', rfl⟩⟩
          · rw [kernelMeaning_pool hwsa (hfromD o'' ho'' hD''),
              kernelMeaning_pool hws (opened_pool ho'')]
          · rw [← names_pool]; exact List.mem_map_of_mem (List.mem_map_of_mem (hfromD o'' ho'' hD''))
        rcases hclosed A o' B hAB s' hs' n hn with hE | rfl | ⟨o'', ho'', hD'', hname⟩
        · -- an environment name here, so not one of `a`'s, so an environment name of `a`
          have hni : n ∈ names inp.envE := by rw [names_envE]; exact hE
          have hna : n ∉ a.names := by
            intro hp
            rw [← names_pool, names, List.map_map, List.mem_map] at hp
            obtain ⟨d, hd, rfl⟩ := hp
            rw [names_envE, List.mem_map] at hni
            obtain ⟨d', hd', hname⟩ := hni
            have := henvd d' hd'
            simp only [Function.comp_apply, meaning_name] at hname
            rw [hname, hfra d hd] at this
            cases this
          have hya : meaning o'.decl ∈ a.envE ++ a.poolE :=
            List.mem_append_right _ (List.mem_map_of_mem hpa')
          have hna' : n ∈ names a.envE := (refs_scope hwsa hya n hn).resolve_right hna
          exact ⟨hagree_env n hna' hni, .inl ⟨hna, hni⟩⟩
        · exact hsame o' ho' hD rfl
        · rw [hs'D] at hD''
          exact hsame o'' (by rw [hAB]; simp [ho'']) hD'' hname
      refine hloc _ _ _ ?_ hha
      refine cone_agree G (hrefs o ho (List.mem_map_of_mem hs)) ?_ (fun n hn ↦ hn.1)
      rintro m y n ⟨hm, (⟨hma, hmi⟩ | ⟨-, o', ho', hD, rfl⟩)⟩ hy hn
      · -- `m` is an environment name of `a`: so is `n`, and of this run too
        rcases kernelMeaning_some hwsa hy with ⟨hyE, hmE, -⟩ | h
        · have hnE := refs_env hwsa hyE n hn
          rw [hm, kernelMeaning_env hws henvd hmi] at hy
          have hni := env_closed hws henvd hmi hy hn
          have hna : n ∉ a.names := by
            intro hp
            have := hwsa.nodup
            rw [names, List.map_append, List.nodup_append] at this
            rw [← names_pool] at hp
            exact this.2.2 _ hnE _ hp rfl
          exact ⟨hagree_env n hnE hni, .inl ⟨hna, hni⟩⟩
        · exact absurd h hma
      · -- `m` is opened here from `a`
        rw [hm, kernelMeaning_pool hws (opened_pool ho')] at hy
        cases hy
        exact hrefs o' ho' hD n hn
    -- the context holds, so the module holds (A7)
    have hctx : ∀ y ∈ inp.context, y.axioms ⊆ P.Ax → S.Holds inp.kernelMeaning y := by
      intro y hy
      simp only [Input.context, List.map_append, List.map_map, Function.comp_def,
        List.mem_append, List.mem_map] at hy
      rcases hy with ⟨d, hd, rfl⟩ | ⟨o, ho, rfl⟩
      · exact hEnv d hd
      · exact hOpen o ho
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hKs
    -- built-in names are the environment's, which are standard (K3)
    have hstd : BuiltinsStd P (inp.context ++ inp.user.map meaning) := by
      intro y hy hb
      rw [scope_eq] at hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
        exact ⟨d, henv.2 e d.name d hge (henvd d hd) hb, rfl⟩
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
        exact absurd hb (hnr d hd)
    have huser := hsound k _ _ (hacc k hk) hctx_ws hstd hctx
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hctx y hy
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
      exact fun _ ↦ huser d hd (hax d hd).1 (hax d hd).2

end MarginModel
