/- Proofs: what statements say, and why every declaration of a good tree holds. -/
import MarginModel.Proofs.Meaning

namespace MarginModel

variable {P : Params}

/-! ### A value depends only on the names it reaches -/

/-- An entry mentions every name of its statement and of its body. -/
def Entry.WF (e : Entry) : Prop :=
  e.stmt.consts ⊆ e.refs ∧ ∀ b, e.body = some b → b.consts ⊆ e.refs

theorem meaning_wf (f : Bool) (d : Decl) : (meaning f d).WF := by
  by_cases h : (f && !d.isThm) = true
  · refine ⟨fun n hn ↦ ?_, fun b hb n hn ↦ ?_⟩
    · simp only [meaning, h, ite_true, List.mem_append]; exact .inl hn
    · simp only [meaning, h, ite_true, Option.some.injEq] at hb ⊢
      subst hb; exact List.mem_append_right _ hn
  · refine ⟨fun n hn ↦ ?_, fun b hb ↦ ?_⟩
    · simp only [meaning, h]; exact hn
    · simp [meaning, h] at hb

theorem value_congr {M M' : ℕ → Option Entry} {x : Entry}
    (hwf : ∀ n e, M n = some e → e.WF) (hag : ∀ n, DependsOn M x n → M n = M' n) :
    ∀ {t v}, Value M t v → (∀ n ∈ t.consts, DependsOn M x n) → Value M' t v := by
  intro t v hv
  induction hv with
  | num k => exact fun _ ↦ .num k
  | const n e b v hM hb _ ih =>
    intro ht
    have hn : DependsOn M x n := ht n (by simp [Term.consts])
    refine .const n e b v (by rw [← hag n hn]; exact hM) hb (ih fun m hm ↦ ?_)
    exact .step n m e hn hM ((hwf n e hM).2 b hb hm)
  | add a b x' y _ _ iha ihb =>
    intro ht
    exact .add a b x' y (iha fun n hn ↦ ht n (by simp [Term.consts, hn]))
      (ihb fun n hn ↦ ht n (by simp [Term.consts, hn]))

/-- **Truth is local.** If two readings agree on every name `x` depends on, `x` holds in
one if it holds in the other. -/
theorem holds_congr {M M' : ℕ → Option Entry} {x : Entry} (hx : x.WF)
    (hwf : ∀ n e, M n = some e → e.WF) (hag : ∀ n, DependsOn M x n → M n = M' n)
    (h : Holds M x) : Holds M' x := by
  rcases hs : x.stmt with _ | ⟨a, b⟩
  · simp [Holds, hs]
  · simp only [Holds, hs] at h ⊢
    obtain ⟨v, ha, hb⟩ := h
    have href : ∀ n ∈ (Stmt.eq a b).consts, DependsOn M x n :=
      fun n hn ↦ .ref n (hx.1 (by rw [hs]; exact hn))
    exact ⟨v, value_congr hwf hag ha (fun n hn ↦ href n (by simp [Stmt.consts, hn])),
      value_congr hwf hag hb (fun n hn ↦ href n (by simp [Stmt.consts, hn]))⟩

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
def Input.envE (inp : Input) : List Entry := inp.envOpened.map (meaning true)
def Input.poolE (inp : Input) : List Entry := inp.pool.map (fun p ↦ meaning p.2 p.1)

theorem kernelMeaning_eq (inp : Input) :
    inp.kernelMeaning = resolve (inp.envE ++ inp.poolE) := by
  funext n; simp only [Input.kernelMeaning, scope_eq, Input.envE, Input.poolE]

theorem names_envE (inp : Input) : names inp.envE = inp.envOpened.map (·.name) := by
  simp [names, Input.envE, List.map_map, Function.comp_def]

theorem kernelMeaning_wf (inp : Input) : ∀ n e, inp.kernelMeaning n = some e → e.WF := by
  intro n e h
  rw [kernelMeaning_eq] at h
  have := (find_name_mem h).1
  simp only [Input.envE, Input.poolE, List.mem_append, List.mem_map] at this
  rcases this with ⟨d, -, rfl⟩ | ⟨p, -, rfl⟩ <;> exact meaning_wf _ _

theorem envMeaning_wf (e : ℕ) : ∀ n y, envMeaning P e n = some y → y.WF := by
  intro n y h
  simp only [envMeaning, Option.map_eq_some_iff] at h
  obtain ⟨d, -, rfl⟩ := h
  exact meaning_wf _ _

/-- What a good run gives the proofs below: its scope is well scoped, its environment
declarations are the environment's, definitions are opened in full, and its interface is
its declarations. -/
theorem RunOK.facts {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop} {i e : ℕ} {Ks : List ℕ}
    (hres : KernelsResolve P) (hKs : Ks ≠ []) {inp : Input} (h : RunOK P i KP Ap e Ks inp) :
    WellScoped (inp.envE ++ inp.poolE) ∧ (∀ d ∈ inp.envOpened, P.envDecl e d.name = some d) ∧
      inp.openedDefsFull ∧ inp.iface ⊆ inp.pool := by
  cases h with
  | mk _ _ _ _ henvd hacc _ _ _ _ hfull hiface _ _ =>
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hKs
    have := hres k _ _ (hacc k hk)
    rw [scope_eq] at this
    exact ⟨this, henvd, hfull, hiface⟩

section run

variable {inp : Input} {e : ℕ} (hws : WellScoped (inp.envE ++ inp.poolE))
  (henvd : ∀ d ∈ inp.envOpened, P.envDecl e d.name = some d) (hfull : inp.openedDefsFull)
include hws

/-- An environment name means, to the run, the environment's declaration. -/
theorem kernelMeaning_env (henvd : ∀ d ∈ inp.envOpened, P.envDecl e d.name = some d)
    {n : ℕ} (hn : n ∈ names inp.envE) : inp.kernelMeaning n = envMeaning P e n := by
  rw [names_envE, List.mem_map] at hn
  obtain ⟨d, hd, rfl⟩ := hn
  rw [kernelMeaning_eq, envMeaning, henvd d hd, Option.map_some]
  exact find_name_of_nodup hws.nodup (List.mem_append_left _ (List.mem_map_of_mem hd))

/-- A declaration of the run means, to the run, the declaration in full. -/
theorem kernelMeaning_pool (hfull : inp.openedDefsFull) {d : Decl} {f : Bool}
    (hp : (d, f) ∈ inp.pool) : inp.kernelMeaning d.name = some (meaning true d) := by
  rw [kernelMeaning_eq, ← pool_meaning hfull hp]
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

theorem mem_names_of_pool {inp : Input} {d : Decl} {f : Bool} (h : (d, f) ∈ inp.pool) :
    d.name ∈ inp.names := List.mem_map_of_mem (f := (·.1.name)) h

theorem mem_pool_of_names {inp : Input} {n : ℕ} (h : n ∈ inp.names) :
    ∃ p ∈ inp.pool, p.1.name = n := List.mem_map.1 h

/-- **Every declaration of a good run holds**, read as the run's kernels read it, if
kernels resolve names and are sound, the environment is correct, and `Ks` is not
empty. -/
theorem runOK_holds {KP : ℕ → Prop} {Ap : ℕ → Msg → Prop} {GoodEnv : ℕ → Prop}
    (hres : KernelsResolve P) (hsound : KernelsSound P) (henv : EnvsTrue P GoodEnv)
    {i e : ℕ} {Ks : List ℕ} (hge : GoodEnv e) (hKs : Ks ≠ []) {inp : Input}
    (h : RunOK P i KP Ap e Ks inp) :
    ∀ y ∈ inp.context ++ inp.user.map (meaning true), Holds inp.kernelMeaning y := by
  induction h with
  | mk inp below _ _ henvd hacc hax _ _ hclosed hfull hiface hrun hopen ih =>
    have hws : WellScoped (inp.envE ++ inp.poolE) := by
      obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hKs
      have := hres k _ _ (hacc k hk); rwa [scope_eq] at this
    -- the environment declarations hold
    have hEnv : ∀ d ∈ inp.envOpened, Holds inp.kernelMeaning (meaning true d) := by
      intro d hd
      have hy : meaning true d ∈ inp.envE := List.mem_map_of_mem hd
      refine holds_congr (meaning_wf _ _) (envMeaning_wf e) ?_ (henv e d.name d hge (henvd d hd))
      refine cone_agree (· ∈ names inp.envE) (refs_env hws hy)
        (fun m y n hm hy hn ↦ env_closed hws henvd hm hy hn)
        (fun n hn ↦ (kernelMeaning_env hws henvd hn).symm)
    -- the opened declarations hold: each holds in its dependency's run, and is read here
    -- as there
    have hOpen : ∀ o ∈ inp.opened, Holds inp.kernelMeaning (meaning true o.decl) := by
      intro o ho
      obtain ⟨hod, ⟨f, hf⟩, -⟩ := hopen o ho
      set a := below o.dep
      obtain ⟨hwsa, henva, hfulla, hifacea⟩ := (hrun o.dep hod).facts hres hKs
      have hpa : (o.decl, f) ∈ a.pool := hifacea hf
      have hha : Holds a.kernelMeaning (meaning true o.decl) := by
        refine ih o.dep hod _ ?_
        rw [scope_eq, ← pool_meaning hfulla hpa]
        exact List.mem_append_right _ (List.mem_map_of_mem hpa)
      -- the names reached: environment names of both runs, or names `a` declares and
      -- this run opens from `a`
      let G (n : ℕ) : Prop := a.kernelMeaning n = inp.kernelMeaning n ∧
        ((n ∉ a.names ∧ n ∈ names inp.envE) ∨
          (n ∈ a.names ∧ ∃ o' ∈ inp.opened, o'.dep = o.dep ∧ o'.decl.name = n))
      have hagree_env : ∀ n, n ∈ names a.envE → n ∈ names inp.envE →
          a.kernelMeaning n = inp.kernelMeaning n := fun n h1 h2 ↦ by
        rw [kernelMeaning_env hwsa henva h1, kernelMeaning_env hws henvd h2]
      have hrefs : ∀ o' ∈ inp.opened, o'.dep = o.dep →
          ∀ n ∈ (meaning true o'.decl).refs, G n := by
        intro o' ho' hdep n hn
        obtain ⟨-, ⟨f', hf'⟩, htag⟩ := hopen o' ho'
        rw [hdep] at hf' htag
        have hpa' : (o'.decl, f') ∈ a.pool := hifacea hf'
        obtain ⟨hcE, hcD⟩ := hclosed o' ho' n hn
        by_cases hna : n ∈ a.names
        · have hnt : n ∉ o'.fromEnv := by
            rw [htag, Input.envRefs, List.mem_filter]
            intro h; exact absurd hna (by simpa using h.2)
          obtain ⟨o'', ho'', hdep'', rfl⟩ := hcD hnt
          replace hdep'' := hdep''.trans hdep
          obtain ⟨-, ⟨f'', hf''⟩, -⟩ := hopen o'' ho''
          rw [hdep''] at hf''
          refine ⟨?_, .inr ⟨hna, o'', ho'', hdep'', rfl⟩⟩
          rw [kernelMeaning_pool hwsa hfulla (hifacea hf''),
            kernelMeaning_pool hws hfull (List.mem_append_left _
              (List.mem_map_of_mem (f := fun o ↦ (o.decl, o.full)) ho''))]
        · have hnt : n ∈ o'.fromEnv := by
            rw [htag, Input.envRefs, List.mem_filter]; exact ⟨hn, by simpa using hna⟩
          have hni : n ∈ names inp.envE := by rw [names_envE]; exact hcE hnt
          have hya : meaning true o'.decl ∈ a.envE ++ a.poolE := by
            rw [← pool_meaning hfulla hpa']
            exact List.mem_append_right _ (List.mem_map_of_mem hpa')
          have hna' : n ∈ names a.envE := (refs_scope hwsa hya n hn).resolve_right hna
          exact ⟨hagree_env n hna' hni, .inl ⟨hna, hni⟩⟩
      refine holds_congr (meaning_wf _ _) (kernelMeaning_wf a) ?_ hha
      refine cone_agree G (hrefs o ho rfl) ?_ (fun n hn ↦ hn.1)
      rintro m y n ⟨hm, (⟨hma, hmi⟩ | ⟨-, o', ho', hdep, rfl⟩)⟩ hy hn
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
        rw [hm, kernelMeaning_pool hws hfull (List.mem_append_left _
          (List.mem_map_of_mem (f := fun o ↦ (o.decl, o.full)) ho'))] at hy
        cases hy
        exact hrefs o' ho' hdep n hn
    -- the context holds, so the module holds (A7)
    have hctx : ∀ y ∈ inp.context, Holds inp.kernelMeaning y := by
      intro y hy
      simp only [Input.context, List.mem_append, List.mem_map] at hy
      rcases hy with ⟨d, hd, rfl⟩ | ⟨o, ho, rfl⟩
      · exact hEnv d hd
      · rw [pool_meaning hfull (List.mem_append_left _
          (List.mem_map_of_mem (f := fun o ↦ (o.decl, o.full)) ho))]
        exact hOpen o ho
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hKs
    have huser := hsound k _ _ (hacc k hk) hctx
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hctx y hy
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
      exact huser d hd (hax d hd)

end MarginModel
