/- Proofs: runs of Margin's guest claim only checked statements (`margin_claims_checked`), and
checked statements are true (`checked_true`). -/
module

public import MarginModel.Spec.Kernels
public import MarginModel.Spec.Proofs.Truth

@[expose] public section

namespace MarginModel

open StrandsLean Abstract

variable {σ : Syntax} {P : Params σ}

/-! ### Statements -/

@[simp] theorem close_env {e : Hash} {M : σ.Name → Option (Entry σ)} {x : Entry σ} :
    (close P e M x).env = e := rfl

@[simp] theorem close_entry {e : Hash} {M : σ.Name → Option (Entry σ)} {x : Entry σ} :
    (close P e M x).entry = x := rfl

/-- A name reached is outside the environment. -/
theorem Reaches.out {e : Hash} {M : σ.Name → Option (Entry σ)} {x : Entry σ} {n : σ.Name}
    (h : Reaches P e M x n) : P.envDecl e n = none := by
  cases h <;> assumption

theorem Reaches.of_agree {e : Hash} {M M' : σ.Name → Option (Entry σ)} {x : Entry σ}
    (h : ∀ n, Reaches P e M x n → M n = M' n) {n : σ.Name} (hn : Reaches P e M x n) :
    Reaches P e M' x n := by
  induction hn with
  | ref n hn he => exact .ref n hn he
  | step m n y hm hy hn he ih => exact .step m n y ih ((h m hm).symm.trans hy) hn he

theorem Reaches.of_agree' {e : Hash} {M M' : σ.Name → Option (Entry σ)} {x : Entry σ}
    (h : ∀ n, Reaches P e M x n → M n = M' n) {n : σ.Name} (hn : Reaches P e M' x n) :
    Reaches P e M x n := by
  induction hn with
  | ref n hn he => exact .ref n hn he
  | step m n y _ hy hn he ih => exact .step m n y ih ((h m ih).trans hy) hn he

/-- Two readings that agree on what `x` reaches give the same statement. -/
theorem close_congr {e : Hash} {M M' : σ.Name → Option (Entry σ)} {x : Entry σ}
    (h : ∀ n, Reaches P e M x n → M n = M' n) : close P e M x = close P e M' x := by
  simp only [close, Stmt.mk.injEq, true_and]
  funext n
  by_cases hn : Reaches P e M x n
  · rw [ite_eq_left hn, ite_eq_left (hn.of_agree h), h n hn]
  · rw [ite_eq_right hn, ite_eq_right fun h' ↦ hn (h'.of_agree' h)]

theorem read_close_env {e : Hash} {M : σ.Name → Option (Entry σ)} {x : Entry σ} {n : σ.Name}
    {d : Decl σ} (h : P.envDecl e n = some d) : (close P e M x).read P n = some (meaning d) := by
  simp [Stmt.read, envMeaning, h]

theorem read_close_reach {e : Hash} {M : σ.Name → Option (Entry σ)} {x : Entry σ} {n : σ.Name}
    (hr : Reaches P e M x n) : (close P e M x).read P n = M n := by
  simp [Stmt.read, envMeaning, close, hr.out, hr]

/-! ### Reading a statement in a closed environment -/

section Closed

variable {GoodEnv : Hash → Prop} (hcl : EnvsClosed P GoodEnv) {e : Hash} (hge : GoodEnv e)
  {M : σ.Name → Option (Entry σ)} (hM : ∀ n d, P.envDecl e n = some d → M n = some (meaning d))
include hcl hge hM

/-- In a closed environment, what an entry depends on is an environment name, or a name
it reaches outside the environment. -/
theorem depends_env_or_reaches {x : Entry σ} {n : σ.Name} (hn : DependsOn M x n) :
    P.envDecl e n ≠ none ∨ Reaches P e M x n := by
  induction hn with
  | ref n hn =>
    by_cases he : P.envDecl e n = none
    · exact .inr (.ref n hn he)
    · exact .inl he
  | step m n y _ hy hn ih =>
    rcases ih with hm | hm
    · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hm
      rw [hM m d hd] at hy
      cases hy
      exact .inl (hcl e m d hge hd n hn)
    · by_cases he : P.envDecl e n = none
      · exact .inr (.step m n y hm hy hn he)
      · exact .inl he

/-- A statement reads what it depends on as the reading it was closed under. -/
theorem agree_close {x : Entry σ} : ∀ n, DependsOn M x n → M n = (close P e M x).read P n := by
  intro n hn
  rcases depends_env_or_reaches hcl hge hM hn with h | h
  · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 h
    rw [hM n d hd, read_close_env hd]
  · rw [read_close_reach h]

/-- And the other way. -/
theorem agree_close' {x : Entry σ} :
    ∀ n, DependsOn ((close P e M x).read P) x n → (close P e M x).read P n = M n := by
  intro n hn
  rcases depends_env_or_reaches hcl hge (fun n d h ↦ read_close_env h) hn with h | h
  · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 h
    rw [hM n d hd, read_close_env hd]
  · clear hn
    have hr : Reaches P e M x n := by
      induction h with
      | ref n hn he => exact .ref n hn he
      | step m n y _ hy hn he ih =>
        rw [read_close_reach ih] at hy
        exact .step m n y ih hy hn he
    rw [read_close_reach hr]

end Closed

/-! ### Checked statements are true -/

/-- A statement of environment `e` holds: layer 1's notion of truth, for Margin. -/
def HoldsIn (P : Params σ) (S : Semantics σ) (e : Hash) (s : (kernels P).Stmt) : Prop :=
  Stmt.env s = e → Stmt.Holds P S s

variable {S : Semantics σ} {GoodEnv : Hash → Prop}

/-- **The base is true**: under A6 and A8, the safe declarations of a correct
environment, with allowed axioms, hold. -/
theorem envBase_true (hloc : S.Local) (henv : EnvsCorrect P S GoodEnv) {e : Hash}
    (hge : GoodEnv e) {s : (kernels P).Stmt} (hb : envBase P e s) : HoldsIn P S e s := by
  intro hs
  obtain ⟨-, n, d, hd, hsafe, hax, hent⟩ := hb
  unfold Stmt.Holds
  rw [hent]
  refine hloc _ _ _ (fun m hm ↦ ?_) (henv.holds e n d hge hd hsafe hax)
  have : P.envDecl e m ≠ none := by
    induction hm with
    | ref m hm => exact henv.closed e n d hge hd m hm
    | step m' m y _ hy hm ih =>
      obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.1 ih
      simp only [envMeaning, hd', Option.map_some, Option.some.injEq] at hy
      subst hy
      exact henv.closed e m' d' hge hd' m hm
  obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.1 this
  simp [Stmt.read, envMeaning, hs, hd']

/-- **Margin's sound kernels are sound in layer 1's sense**: if kernel `k` is sound
(A7), meaning is local (A8) and environment `e` is correct (A6), `k` accepts a statement
of `e` only if it holds whenever its context does. -/
theorem kernels_sound {Sound : Kernel → Prop} (hloc : S.Local) (henv : EnvsCorrect P S GoodEnv)
    (hsound : KernelsSound P S Sound) {e : Hash} (hge : GoodEnv e) {k : Kernel} (hk : Sound k) :
    (kernels P).Sound (HoldsIn P S e) k := by
  intro ctx s p hacc ih hs
  obtain ⟨cx, user, M, d, hk', hd, hseq, -, hcomp, hM, hb, hws, hkinds, hax1, hax2, hctx⟩ := hacc
  rw [hs] at hseq hM hb hctx
  have hstd : BuiltinsStd P M := fun n y hy hbn ↦ by
    obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.1 (hb n y hy hbn)
    rw [hM n d' hd'] at hy
    cases hy
    exact ⟨d', henv.builtins e n d' hge hd' hbn, rfl⟩
  have hctxH : ∀ y ∈ cx, ∀ y', M y.name = some y' → y'.axioms ⊆ P.Ax → S.Holds M y' := by
    intro y hy y' hy' hax
    exact hloc _ _ _ (agree_close' henv.closed hge hM) (ih _ (hctx y hy y' hy' hax) rfl)
  have := hsound k cx user hk hk' hws M hcomp hstd hctxH (fun d hd ↦ (hkinds d hd).1)
    (fun d hd ↦ (hkinds d hd).2) d hd hax1 hax2
  rw [hseq]
  exact hloc _ _ _ (agree_close henv.closed hge hM) this

/-- **Checked statements are true**: if kernel `k` is sound (A7), meaning is local (A8)
and environment `e` is correct (A6), every statement in `e` that `k` checked from `e`'s
base holds. -/
theorem checked_true {Sound : Kernel → Prop} (hloc : S.Local) (henv : EnvsCorrect P S GoodEnv)
    (hsound : KernelsSound P S Sound) {e : Hash} (hge : GoodEnv e) {k : Kernel} (hk : Sound k)
    {s : (kernels P).Stmt} (h : Checked (kernels P) k (envBase P e) s) (hs : Stmt.env s = e) :
    Stmt.Holds P S s :=
  h.holds (kernels_sound hloc henv hsound hge hk) (fun _ ↦ envBase_true hloc henv hge) hs

/-- A shown entry, read as a reader reads it, holds if its statement does. -/
theorem shown_holds {S : Semantics σ} {GoodEnv : Hash → Prop} (hloc : S.Local)
    (hcl : EnvsClosed P GoodEnv) {e : Hash} (hge : GoodEnv e) {E : List (Entry σ)} {x : Entry σ}
    (h : (close P e (readerMeaning P e E) x).Holds P S) : S.Holds (readerMeaning P e E) x :=
  hloc _ _ _ (agree_close' hcl hge fun _ _ hd ↦ readerMeaning_env E hd) h

/-! ### Runs of the guest claim only checked statements -/

variable {KP : Principal → Prop} {Ap : Principal → Msg → Prop} {i : Image}

/-- What a good run gives the proofs below, with no assumption on kernels. -/
theorem RunOK.basics {e : Hash} {Ks : List Kernel} {inp : Input P}
    (h : RunOK P i KP Ap e Ks inp) :
    inp.env = e ∧ (∀ d ∈ inp.envOpened, ∀ n ∈ d.names, P.envDecl e n = some d) ∧
      inp.iface ⊆ inp.pool ∧ (inp.envNames ++ inp.names).Nodup := by
  cases h with
  | mk _ _ _ he henvd _ _ _ _ _ _ _ _ hiface _ _ _ _ hnu _ => exact ⟨he, henvd, hiface, hnu⟩

/-- **Every declaration of a good run was checked** by each kernel `k` that the tree
lists, from the environment's base: read in full, it is a statement `k` checked. -/
theorem runOK_checked {e : Hash} {Ks : List Kernel} {k : Kernel} (hk : k ∈ Ks) {inp : Input P}
    (h : RunOK P i KP Ap e Ks inp) :
    ∀ x ∈ inp.pool, x.axioms ⊆ P.Ax →
      Checked (kernels P) k (envBase P e) (close P e (inp.fullMeaning P) x) := by
  have hfr := h.pool_fresh
  have hnr := h.pool_notReserved
  induction h with
  | mk inp below _ he henvd hacc hax _ _ hctx_ws hclosed _ _ _ hrun hopen hes hus hnu hna ih =>
    subst he
    have hnd := full_nodup hnu
    -- the opened declarations were checked: each in the run of one of its dependencies,
    -- where it reads as here
    have hOpen : ∀ o ∈ inp.opened, o.entry.axioms ⊆ P.Ax →
        Checked (kernels P) k (envBase P inp.env) (close P inp.env (inp.fullMeaning P) o.entry) := by
      intro o ho hoax
      obtain ⟨hne, hsrc⟩ := hopen o ho
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hod, hf⟩ := hsrc s hs
      set D := s.dep
      set a := below D
      obtain ⟨hea, -, hifacea, hnua⟩ := (hrun D hod).basics
      have hca := ih D hod (hrun D hod).pool_fresh (hrun D hod).pool_notReserved _
        (hifacea hf) hoax
      have hfromD : ∀ o' ∈ inp.opened, D ∈ o'.sources.map (·.dep) → o'.entry ∈ a.pool := by
        intro o' ho' hD
        obtain ⟨s', hs', hs'D⟩ := List.mem_map.1 hD
        have := ((hopen o' ho').2 s' hs').2
        rw [hs'D] at this
        exact hifacea this
      -- the names reached: names this run opens from `D`
      let G (n : σ.Name) : Prop := ∃ o' ∈ inp.opened, D ∈ o'.sources.map (·.dep) ∧ n ∈ o'.entry.names
      have hrefs : ∀ o' ∈ inp.opened, D ∈ o'.sources.map (·.dep) →
          ∀ n ∈ o'.entry.refs, P.envDecl inp.env n = none → G n := by
        intro o' ho' hD n hn hne
        obtain ⟨A, B, hAB⟩ := List.append_of_mem ho'
        obtain ⟨s', hs', hs'D⟩ := List.mem_map.1 hD
        rcases hclosed A o' B hAB s' hs' n hn with hE | hn' | ⟨o'', ho'', hD'', hname⟩
        · simp only [Input.envNames, List.mem_flatMap] at hE
          obtain ⟨d, hd, hnd⟩ := hE
          rw [henvd d hd n hnd] at hne
          cases hne
        · exact ⟨o', ho', hD, hn'⟩
        · rw [hs'D] at hD''
          exact ⟨o'', by rw [hAB]; simp [ho''], hD'', hname⟩
      have hreach : ∀ n, Reaches P inp.env (a.fullMeaning P) o.entry n → G n := by
        intro n hn
        induction hn with
        | ref n hn he => exact hrefs o ho (List.mem_map_of_mem hs) n hn he
        | step m n y _ hy hn he ih =>
          obtain ⟨o', ho', hD, hm⟩ := ih
          rw [fullMeaning_pool (full_nodup hnua) (hfromD o' ho' hD) hm] at hy
          cases hy
          exact hrefs o' ho' hD n hn he
      rw [← close_congr fun n hn ↦ ?_]
      · exact hca
      · obtain ⟨o', ho', hD, hn'⟩ := hreach n hn
        rw [fullMeaning_pool (full_nodup hnua) (hfromD o' ho' hD) hn',
          fullMeaning_pool hnd (opened_pool ho') hn']
    -- the context, read in full, as statements: each was checked
    classical
    let ctx : List (kernels P).Stmt := inp.context.filterMap fun y ↦
      (inp.fullMeaning P y.name).bind fun y' ↦
        if y'.axioms ⊆ P.Ax then some (close P inp.env (inp.fullMeaning P) y') else none
    have hctxC : ∀ c ∈ ctx, Checked (kernels P) k (envBase P inp.env) c := by
      intro c hc
      obtain ⟨y, hy, hc⟩ := List.mem_filterMap.1 hc
      obtain ⟨y', hy', hc⟩ := Option.bind_eq_some_iff.1 hc
      split_ifs at hc with hax'
      cases hc
      simp only [Input.context, List.mem_append, List.mem_map] at hy
      rcases hy with ⟨d, hd, rfl⟩ | ⟨o, ho, rfl⟩
      · have hdd := henvd d hd d.name (by simp [Decl.names])
        rw [envEntry_name, fullMeaning_env hfr henvd hdd] at hy'
        cases hy'
        exact .base _ ⟨rfl, d.name, d, hdd, hes d hd, hax', rfl⟩
      · rw [fullMeaning_pool hnd (opened_pool ho) (by simp [Entry.names])] at hy'
        cases hy'
        exact hOpen o ho hax'
    -- the module's declarations: the kernel accepted them, in that context
    have hUser : ∀ d ∈ inp.user, Checked (kernels P) k (envBase P inp.env)
        (close P inp.env (inp.fullMeaning P) (meaning d)) := by
      intro d hd
      refine .step ctx _ d.body ⟨inp.context, inp.user, inp.fullMeaning P, d, hacc k hk, hd, rfl,
        rfl, fullMeaning_completes hnd hfr henvd, fun n d' h' ↦ fullMeaning_env hfr henvd h', ?_,
        hctx_ws, fun d hd ↦ ⟨hna d hd, hus d hd⟩, (hax d hd).1, (hax d hd).2, ?_⟩ hctxC
      · intro n y hy hb hne
        change P.envDecl inp.env n = none at hne
        unfold Input.fullMeaning at hy
        split at hy
        · rename_i y' hy'
          cases hy
          obtain ⟨hyS, hn⟩ := resolve_mem hy'
          rcases List.mem_append.1 hyS with h' | h'
          · obtain ⟨d, hd', rfl⟩ := List.mem_map.1 h'
            rw [henvd d hd' n (by simpa [meaning, Entry.names, Decl.names] using hn)] at hne
            cases hne
          · exact hnr _ h' n hn hb
        · simp [envMeaning, hne] at hy
      · intro y hy y' hy' hax'
        exact List.mem_filterMap.2 ⟨y, hy, by simp only [hy', Option.bind_some, ite_eq_left hax']; rfl⟩
    intro x hx hax'
    simp only [Input.pool, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨o, ho, rfl⟩ | ⟨d, hd, rfl⟩
    · exact hOpen o ho hax'
    · exact hUser d hd

/-- **An interface entry reads, as a reader reads it, as the run read it in full**: the
names it reaches outside the environment are the interface's. -/
theorem iface_close {inp : Input P} {w : Msg} (hc : ∀ c : Check, c.Needed → c.holds P w inp)
    {x : Entry σ} (hx : x ∈ inp.iface) :
    close P inp.env (readerMeaning P inp.env inp.iface) x = close P inp.env (inp.fullMeaning P) x := by
  have hnd := full_nodup (hc .namesUnique (by decide))
  have hpool : inp.iface ⊆ inp.pool := fun x hx ↦ (hc .ifaceCone (by decide) x hx).mem
  have hread : ∀ x' ∈ inp.iface, ∀ n ∈ x'.names, P.envDecl inp.env n = none →
      readerMeaning P inp.env inp.iface n = some x' ∧ inp.fullMeaning P n = some x' :=
    fun x' hx' n hn he ↦
      ⟨by rw [readerMeaning_other _ he]
          exact resolve_of_sub hnd (fun y hy ↦ List.mem_append_right _ (hpool hy)) hx' hn,
        fullMeaning_pool hnd (hpool hx') hn⟩
  have hreach : ∀ n, Reaches P inp.env (readerMeaning P inp.env inp.iface) x n →
      ∃ x' ∈ inp.iface, n ∈ x'.names := by
    intro n hn
    induction hn with
    | ref n hn he => exact iface_refs hc hx hn he
    | step m n y hm hy hn he ih =>
      obtain ⟨x', hx', hm'⟩ := ih
      rw [(hread x' hx' m hm' hm.out).1] at hy
      cases hy
      exact iface_refs hc hx' hn he
  refine close_congr fun n hn ↦ ?_
  obtain ⟨x', hx', hn'⟩ := hreach n hn
  rw [(hread x' hx' n hn' hn.out).1, (hread x' hx' n hn' hn.out).2]

/-- The entries an interface root commits to as public leaves are the leaves. -/
theorem ifaceOf_eq {J : Journal} {E : List (Entry σ)} (h : P.C.commit (E.map .pub) = J.iface) :
    ifaceOf P J = E := by
  have hex : ∃ E : List (Entry σ), P.C.commit (E.map .pub) = J.iface := ⟨E, h⟩
  simp only [ifaceOf, hex, ↓reduceDIte]
  have := P.C.commit_inj (hex.choose_spec.trans h.symm)
  exact List.map_injective_iff.2 (fun a b h ↦ by cases h; rfl) this

/-- The entries a run's root commits to as public leaves: its interface, or none (a
module run commits private leaves). -/
theorem ifaceOf_out (inp : Input P) :
    ifaceOf P (out P inp) = inp.iface ∨ ifaceOf P (out P inp) = [] := by
  by_cases hex : ∃ E : List (Entry σ), P.C.commit (E.map .pub) = (out P inp).iface
  · obtain ⟨E, hE⟩ := hex
    rw [ifaceOf_eq hE]
    have := P.C.commit_inj hE
    unfold ifaceLeaves at this
    split at this
    · exact .inl (List.map_injective_iff.2 (fun a b h ↦ by cases h; rfl) this)
    · right
      cases E with
      | nil => rfl
      | cons a E =>
        cases hi : inp.iface with
        | nil => simp [hi] at this
        | cons b l => simp [hi, List.mapIdx_cons] at this
  · right
    simp only [ifaceOf, hex, ↓reduceDIte]

variable {Good : Image → Prop} {run : Check → Prop}

/-- **Runs of the guest claim only checked statements**: a valid receipt of a good image
claims statements that every kernel its journal lists checked, from its environment. -/
theorem margin_claims_checked (hrun : ∀ c : Check, c.Needed → run c) {J : Journal} (hG : Good i)
    (hv : Valid (guestWith P Good run) Good KP Ap i (.jr J)) :
    ∀ s ∈ (claims P i J : List (kernels P).Stmt), ∀ k ∈ J.kernels,
      Checked (kernels P) k (envBase P J.env) s := by
  intro s hs k hk
  unfold claims at hs
  split at hs
  swap
  · simp at hs
  rename_i hself
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
  obtain ⟨-, htree⟩ := valid_inv (guest_preserves hrun) hG hv J rfl hself
  obtain ⟨inp, w, rfl, hc, hrunok, -⟩ := htree [k] (by simpa using hk)
  have hc' : ∀ c : Check, c.Needed → c.holds P w inp := fun c h ↦ hc c (hrun c h)
  rcases ifaceOf_out inp with h | h
  · rw [h] at hx ⊢
    show Checked (kernels P) k (envBase P inp.env) (close P inp.env (readerMeaning P inp.env inp.iface) x)
    rw [iface_close hc' hx]
    have hxp := hrunok.iface_pool hx
    exact runOK_checked (List.mem_singleton_self k) hrunok x hxp (hrunok.pool_axioms x hxp)
  · rw [h] at hx
    simp at hx

/-- **The journal does not depend on proofs**: two runs of a good image, on inputs of the
same shape, commit the same journal. `out` reads no module declaration: the interface,
its leaves and its root are made of entries. -/
theorem margin_proof_free {w : Msg} {inp inp' : Input P} {j j' : Msg} (hG : Good i)
    (hr : (guestWith P Good run).Run i w inp j) (hr' : (guestWith P Good run).Run i w inp' j')
    (hs : SameShape inp inp') : j = j' := by
  rw [(hr.2 hG).1, (hr'.2 hG).1]
  have h1 : out P inp = out P { inp with user := [] } := rfl
  have h2 : out P inp' = out P { inp' with user := [] } := rfl
  rw [h1, h2, hs.1]

end MarginModel
