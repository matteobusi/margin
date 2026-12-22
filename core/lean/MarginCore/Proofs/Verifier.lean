/-
# Proofs: the core's verifier passes layer 2's checks

If `verifier::admit` passes, every check of layer 2's verifier holds but `allLeaves`
(`admit_holds`); if `verifier::verify` passes, all do (`verify_holds`). Conversely, the
core's verifier accepts the receipt of a public run that it admits, shown the run's
interface (`admits_accepts`).
-/
module

public import MarginCore.Proofs.Guest

@[expose] public section

namespace MarginCore

open Aeneas Aeneas.Std Result StrandsLean
open margin_core
open MarginModel hiding Input Opening Source
open MarginModel.Formats (DeclForm)

variable {N E T S D K M : Type} [DeclForm N E T] {H : host.Host S N T D K M}
  {W : Ideal N E T D K M} {h₀ : S} {v : data.Policy D K} {now : Std.U64}
  {l : data.TrustLists D K} {i : D} {j : data.Journal D K M}

/-- **What `verifier::admit` checks.** -/
theorem admit_ok : verifier.admit H h₀ v now l i j = ok (.Ok ()) ↔
    verifier.config_ok H v = ok true ∧ verifier.lists_ok H v l = ok true ∧
    verifier.signed H h₀ v l = ok true ∧ verifier.recent H v now l = ok true ∧
    j.is_public = true ∧ H.digest_eq j.self_id i = ok true ∧ H.receipt h₀ j = ok true ∧
    verifier.image_trusted H v l i j = ok true ∧
    verifier.meets H v.require.deref j.kernels.deref = ok true ∧
    verifier.env_trusted H v l j = ok true ∧ verifier.pair_ok H v i j = ok true := by
  unfold verifier.admit
  simp only [step_ok, test_ok, and_true]

theorem verify_ok {leaves : Slice (data.Item N T)} :
    verifier.verify H h₀ v now l i j leaves = ok (.Ok ()) ↔
      verifier.all_leaves H j leaves = ok true ∧ verifier.admit H h₀ v now l i j = ok (.Ok ()) := by
  unfold verifier.verify
  exact step_ok

theorem image_inj {a b : D} : W.image a = W.image b ↔ a = b := by
  refine ⟨fun h ↦ W.digest_inj (Hash.id_injective ?_), fun h ↦ h ▸ rfl⟩
  simpa [Ideal.image] using h

theorem not_revoked {s : data.Status} (h : verifier.revoked s = ok false) :
    Ideal.status s ≠ .revoked := by
  unfold verifier.revoked at h
  cases s <;> simp_all [Ideal.status]

theorem clauses_ok_ok {l : alloc.vec.Vec (alloc.vec.Vec K)} (h : verifier.clauses_ok l.deref = ok true) :
    (l.val.map fun c ↦ c.val.map W.kernel) ≠ [] ∧ ∀ c ∈ l.val.map (fun c ↦ c.val.map W.kernel), c ≠ [] := by
  call at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun h0 ↦ ?_, fun c' hc' h0 ↦ ?_⟩
  · have : l.val = [] := by simpa using h0
    have : 0 < l.deref.val.length := by scalar_tac
    simp_all
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    have h := all_ok.1 h2 c (by simpa using hc)
    call at h
    have h0 : c.val = [] := by simpa using h0
    have : 0 < c.val.length := by scalar_tac
    simp_all

theorem meets_ok (C : Correct H W) {p : alloc.vec.Vec (alloc.vec.Vec K)} {ks : alloc.vec.Vec K}
    (h : verifier.meets H p.deref ks.deref = ok true) :
    ∀ c ∈ p.val.map (fun c ↦ c.val.map W.kernel), ∃ k ∈ c, k ∈ ks.val.map W.kernel := by
  call at h
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
  have h := all_ok.1 h c (by simpa using hc)
  call at h
  obtain ⟨k, hk, h⟩ := any_true h
  call at h
  exact ⟨W.kernel k, List.mem_map_of_mem (by simpa using hk), List.mem_map_of_mem (by simpa using has_kernel_ok C h)⟩

theorem nodup_of_prefix {α β : Type} {l : List α} {f : α → β}
    (h : ∀ k a, l[k]? = some a → ∀ b ∈ l.take k, f b ≠ f a) : (l.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.pairwise_iff_getElem.2 fun i i' hi hi' hlt ↦
    h i' _ (List.getElem?_eq_getElem hi') _ (List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩)

theorem images_once_ok (C : Correct H W) {l : alloc.vec.Vec (data.ImageEntry D K)}
    (h : verifier.images_once H l.deref = ok true) :
    ((l.val.map W.imageEntry).map (·.image)).Nodup := by
  call at h
  rw [List.map_map]
  refine nodup_of_prefix fun k a ha b hb he ↦ ?_
  obtain ⟨t, ht, h⟩ := all_prefix_ok h k a (by simpa using ha)
  call at h
  have h := any_false.1 (h.resolve_right (by simp)).1 b (by rw [ht]; simpa using hb)
  call at h
  exact absurd ((C.digest_eq h).2 (image_inj.1 he)) (by simp)

theorem envs_once_ok (C : Correct H W) {l : alloc.vec.Vec (data.EnvEntry D K)}
    (h : verifier.envs_once H l.deref = ok true) :
    ((l.val.map W.envEntry).map (·.root)).Nodup := by
  call at h
  rw [List.map_map]
  refine nodup_of_prefix fun k a ha b hb he ↦ ?_
  obtain ⟨t, ht, h⟩ := all_prefix_ok h k a (by simpa using ha)
  call at h
  have h := any_false.1 (h.resolve_right (by simp)).1 b (by rw [ht]; simpa using hb)
  call at h
  exact absurd ((C.digest_eq h).2 (W.digest_inj he)) (by simp)

theorem no_revoked_image_ok (C : Correct H W) {l : alloc.vec.Vec (data.ImageEntry D K)}
    (h : verifier.no_revoked_image H l.deref i = ok true) :
    ∀ c ∈ l.val.map W.imageEntry, c.image = W.image i → c.status ≠ .revoked := by
  call at h
  intro c' hc' he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
  have h := all_ok.1 h c (by simpa using hc)
  call at h
  rcases h with h | ⟨-, h⟩
  · exact absurd ((C.digest_eq h).2 (image_inj.1 he)) (by simp)
  · exact not_revoked (h.resolve_right (by simp)).1

theorem no_revoked_env_ok (C : Correct H W) {r : D} {l : alloc.vec.Vec (data.EnvEntry D K)}
    (h : verifier.no_revoked_env H l.deref r = ok true) :
    ∀ c ∈ l.val.map W.envEntry, c.root = W.digest r → c.status ≠ .revoked := by
  call at h
  intro c' hc' he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
  have h := all_ok.1 h c (by simpa using hc)
  call at h
  rcases h with h | ⟨-, h⟩
  · exact absurd ((C.digest_eq h).2 (W.digest_inj he)) (by simp)
  · exact not_revoked (h.resolve_right (by simp)).1

/-- Trusted entries: the pinned one, if there is one; else the manifest's, if used. -/
theorem trusted {β γ : Type} [DecidableEq γ] {f : β → γ} {A B : List β} {use : Bool} {r : γ} {q : β → Prop}
    (hA : (A.map f).Nodup) (hB : (B.map f).Nodup)
    (h : ((∃ a ∈ A, f a = r) ∧ ∃ a ∈ A, f a = r ∧ q a) ∨
      (∀ a ∈ A, f a ≠ r) ∧ use = true ∧ ∃ b ∈ B, f b = r ∧ q b) :
    (∃ c ∈ A ++ (if use then B.filter (f · ∉ A.map f) else []), f c = r ∧ q c) ∧
    ∀ c ∈ A ++ (if use then B.filter (f · ∉ A.map f) else []), f c = r → q c := by
  have once : ∀ {l : List β}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b :=
    fun h _ _ ha hb he ↦ List.inj_on_of_nodup_map h ha hb he
  rcases h with ⟨-, a, ha, har, hq⟩ | ⟨hno, rfl, b, hb, hbr, hq⟩
  · refine ⟨⟨a, List.mem_append_left _ ha, har, hq⟩, fun c hc hcr ↦ ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact once hA hc ha (hcr.trans har.symm) ▸ hq
    · split at hc
      · have := (List.mem_filter.1 hc).2
        simp only [decide_eq_true_eq] at this
        exact absurd (List.mem_map.2 ⟨a, ha, har.trans hcr.symm⟩) this
      · cases hc
  · have hn : ∀ b, f b = r → f b ∉ A.map f := fun b hb hm ↦ by
      obtain ⟨a, ha, he⟩ := List.mem_map.1 hm
      exact hno a ha (he.trans hb)
    refine ⟨⟨b, List.mem_append_right _ ?_, hbr, hq⟩, fun c hc hcr ↦ ?_⟩
    · rw [ite_eq_left rfl]
      exact List.mem_filter.2 ⟨hb, by simpa using hn b hbr⟩
    · rcases List.mem_append.1 hc with hc | hc
      · exact absurd hcr (hno c hc)
      · rw [ite_eq_left rfl] at hc
        exact once hB (List.mem_filter.1 hc).1 hb (hcr.trans hbr.symm) ▸ hq

theorem image_ok_ok (C : Correct H W) {c : data.ImageEntry D K}
    (h : verifier.image_ok H v c i j = ok true) :
    (W.imageEntry c).image = W.image i ∧ (W.imageEntry c).status ≠ .revoked ∧
      (∀ k ∈ (W.journal j).kernels, k ∈ (W.imageEntry c).kernels) ∧
      (W.imageEntry c).format = (W.policy v).format := by
  call at h
  obtain ⟨-, -, h1, h2, h3, h4, -⟩ := h
  refine ⟨congrArg W.image ((C.digest_eq h1).1 rfl), not_revoked h2, fun k' hk' ↦ ?_, congrArg (·.val) h4⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (show k' ∈ j.kernels.val.map W.kernel from hk')
  have h := all_ok.1 h3 k (by simpa using hk)
  call at h
  exact List.mem_map_of_mem (by simpa using has_kernel_ok C h)

theorem env_ok_ok (C : Correct H W) {e : data.EnvEntry D K}
    (h : verifier.env_ok H v e j = ok true) :
    (W.envEntry e).root = (W.journal j).env ∧ (W.envEntry e).status ≠ .revoked ∧
      (∀ c ∈ (W.policy v).envRequire, ∃ k ∈ c, k ∈ (W.envEntry e).checkedBy) ∧
      (W.envEntry e).format = (W.policy v).format := by
  call at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨congrArg W.digest ((C.digest_eq h1).1 rfl), not_revoked h2, meets_ok C h3,
    congrArg (·.val) (of_decide_eq_true h4)⟩

theorem pinned_image_ok (C : Correct H W) {b : Bool} (h : verifier.pinned_image H v i = ok b) :
    b = true ↔ ∃ c ∈ (W.policy v).pinnedImages, c.image = W.image i := by
  call at h
  cases b with
  | true =>
    obtain ⟨c, hc, h⟩ := any_true h
    call at h
    simp only [true_iff]
    exact ⟨_, List.mem_map_of_mem (by simpa using hc), congrArg W.image ((C.digest_eq h).1 rfl)⟩
  | false =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨c', hc', he⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    have h := any_false.1 h c (by simpa using hc)
    call at h
    exact absurd ((C.digest_eq h).2 (image_inj.1 he)) (by simp)

theorem pinned_env_ok (C : Correct H W) {r : D} {b : Bool} (h : verifier.pinned_env H v r = ok b) :
    b = true ↔ ∃ e ∈ (W.policy v).pinnedEnvs, e.root = W.digest r := by
  call at h
  cases b with
  | true =>
    obtain ⟨c, hc, h⟩ := any_true h
    call at h
    simp only [true_iff]
    exact ⟨_, List.mem_map_of_mem (by simpa using hc), congrArg W.digest ((C.digest_eq h).1 rfl)⟩
  | false =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨c', hc', he⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    have h := any_false.1 h c (by simpa using hc)
    call at h
    exact absurd ((C.digest_eq h).2 (W.digest_inj he)) (by simp)

/-- What an image entry that vouches for `j` says. -/
def ImageOK (W : Ideal N E T D K M) (v : data.Policy D K) (j : data.Journal D K M) (c : ImageEntry) :
    Prop :=
  c.status ≠ .revoked ∧ (∀ k ∈ (W.journal j).kernels, k ∈ c.kernels) ∧ c.format = (W.policy v).format

/-- What an environment entry that vouches for `j` says. -/
def EnvOK (W : Ideal N E T D K M) (v : data.Policy D K) (e : EnvEntry) : Prop :=
  e.status ≠ .revoked ∧ (∀ c ∈ (W.policy v).envRequire, ∃ k ∈ c, k ∈ e.checkedBy) ∧
    e.format = (W.policy v).format

theorem image_listed_ok (C : Correct H W) (ho : verifier.lists_ok H v l = ok true)
    (h : verifier.image_listed H v l i j = ok true) :
    (∃ c ∈ (W.policy v).images (W.lists l), c.image = W.image i ∧ ImageOK W v j c) ∧
    ∀ c ∈ (W.policy v).images (W.lists l), c.image = W.image i → ImageOK W v j c := by
  call at ho
  obtain ⟨h1, -, h2, -⟩ := ho
  refine trusted (f := ImageEntry.image) (images_once_ok C h2) (images_once_ok C h1) ?_
  call at h
  rcases h with ⟨hp, hu, h⟩ | ⟨hp, h⟩
  · refine .inr ⟨fun a ha he ↦ absurd ((pinned_image_ok C hp).2 ⟨a, ha, he⟩) (by simp), hu, ?_⟩
    obtain ⟨c, hc, h⟩ := any_true h
    call at h
    exact ⟨_, List.mem_map_of_mem (by simpa using hc), image_ok_ok C h⟩
  · refine .inl ⟨(pinned_image_ok C hp).1 rfl, ?_⟩
    obtain ⟨c, hc, h⟩ := any_true h
    call at h
    exact ⟨_, List.mem_map_of_mem (by simpa using hc), image_ok_ok C h⟩

theorem env_listed_ok (C : Correct H W) (ho : verifier.lists_ok H v l = ok true)
    (h : verifier.env_listed H v l j = ok true) :
    (∃ e ∈ (W.policy v).envs (W.lists l), e.root = (W.journal j).env ∧ EnvOK W v e) ∧
    ∀ e ∈ (W.policy v).envs (W.lists l), e.root = (W.journal j).env → EnvOK W v e := by
  call at ho
  obtain ⟨-, h1, -, h2⟩ := ho
  refine trusted (f := EnvEntry.root) (envs_once_ok C h2) (envs_once_ok C h1) ?_
  call at h
  rcases h with ⟨hp, hu, h⟩ | ⟨hp, h⟩
  · refine .inr ⟨fun a ha he ↦ absurd ((pinned_env_ok C hp).2 ⟨a, ha, he⟩) (by simp), hu, ?_⟩
    obtain ⟨c, hc, h⟩ := any_true h
    call at h
    exact ⟨_, List.mem_map_of_mem (by simpa using hc), env_ok_ok C h⟩
  · refine .inl ⟨(pinned_env_ok C hp).1 rfl, ?_⟩
    obtain ⟨c, hc, h⟩ := any_true h
    call at h
    exact ⟨_, List.mem_map_of_mem (by simpa using hc), env_ok_ok C h⟩

/-- **What `admit` passes, layer 2's verifier passes**, but for the check of the leaves. -/
theorem admit_holds (C : Correct H W) {sigs : Msg} (hs : Says H W h₀ sigs)
    (h : verifier.admit H h₀ v now l i j = ok (.Ok ())) (shown : List (Entry (syn N E T))) (c : VCheck)
    (hc : c ≠ .allLeaves) :
    c.holds (params H W) (W.policy v) (W.lists l) sigs (W.image i) (W.journal j) shown := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, -⟩ := admit_ok.1 h
  unfold verifier.image_trusted at h8
  steps at h8
  obtain ⟨h81, h82, h83⟩ := h8
  have hi := image_listed_ok C h2 h83
  unfold verifier.env_trusted at h10
  steps at h10
  obtain ⟨h101, h102, h103⟩ := h10
  have he := env_listed_ok C h2 h103
  cases c with
  | configOK =>
    unfold verifier.config_ok at h1
    steps at h1
    exact ⟨(clauses_ok_ok (W := W) h1.1).1, (clauses_ok_ok (W := W) h1.1).2,
      (clauses_ok_ok (W := W) h1.2).1, (clauses_ok_ok (W := W) h1.2).2⟩
  | listsOK =>
    unfold verifier.lists_ok at h2
    steps at h2
    exact ⟨fun _ ↦ ⟨images_once_ok C h2.1, envs_once_ok C h2.2.1⟩, images_once_ok C h2.2.2.1,
      envs_once_ok C h2.2.2.2⟩
  | signed =>
    intro hu
    have hu : v.use_lists = true := hu
    unfold verifier.signed at h3
    rw [hu] at h3
    exact hs.lists_signed (by simpa using h3)
  | recent =>
    intro hu
    have hu : v.use_lists = true := hu
    unfold verifier.recent at h4
    rw [hu] at h4
    show v.min_sequence.val ≤ l.sequence.val
    simp only [ite_true] at h4
    split at h4
    · scalar_tac
    · simp at h4
  | imageListed =>
    obtain ⟨⟨c, hc, hci, hok⟩, -⟩ := hi
    refine ⟨⟨c, hc, hci, hok.1⟩, fun c hc ↦ ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact no_revoked_image_ok C h81 c hc
    · exact no_revoked_image_ok C h82 c hc
  | isPublic => exact h5
  | selfId => exact congrArg W.image ((C.digest_eq h6).1 rfl)
  | kernelsListed =>
    obtain ⟨⟨c, hc, hci, hok⟩, -⟩ := hi
    exact fun k hk ↦ ⟨c, hc, hci, hok.1, hok.2.1 k hk⟩
  | policy => exact meets_ok C h9
  | envListed =>
    obtain ⟨⟨e, hm, her, hok⟩, -⟩ := he
    refine ⟨⟨e, hm, her, hok.1, hok.2.1⟩, fun e hm ↦ ?_⟩
    rcases List.mem_append.1 hm with hm | hm
    · exact no_revoked_env_ok C h101 e hm
    · exact no_revoked_env_ok C h102 e hm
  | formats => exact ⟨fun c hc hci ↦ (hi.2 c hc hci).2.2, fun e hm her ↦ (he.2 e hm her).2.2⟩
  | allLeaves => exact absurd rfl hc

theorem all_leaves_ok (C : Correct H W) {leaves : Slice (data.Item N T)}
    (h : verifier.all_leaves H j leaves = ok true) :
    (merkle W.tree).commit ((leaves.val.map itemEntry).map .pub) = W.digest j.iface := by
  call at h
  obtain ⟨hr, l, hl, o, -, h⟩ := h
  rw [(commits_ok C h).2, treeRoot_leaves]
  congr 1
  obtain ⟨hlen, hl⟩ := map_ok.1 hl
  refine List.ext_getElem? fun k ↦ ?_
  cases hk : leaves.val[k]? with
  | none =>
    have : l.val[k]? = none := by rw [List.getElem?_eq_none_iff] at hk ⊢; omega
    simp [hk, this]
  | some y =>
    obtain ⟨d, hd, hc⟩ := hl (idx k (by
      have := (List.getElem?_eq_some_iff.1 hk).1; have := leaves.property; omega)) y (by simpa using hk)
    simp only [idx_val] at hd
    have hy := is_read_ok C (all_ok.1 hr y (List.mem_of_getElem? hk))
    call at hc
    call at hc
    simp [hk, hd, hy.entryOf, C.hash_public_leaf hc hy.entry]

/-- **What `verify` accepts, layer 2's verifier accepts.** -/
theorem verify_holds (C : Correct H W) {sigs : Msg} (hs : Says H W h₀ sigs)
    {leaves : Slice (data.Item N T)} (h : verifier.verify H h₀ v now l i j leaves = ok (.Ok ())) :
    VAccepts (params H W) (W.policy v) (W.lists l) sigs (W.image i) (W.journal j)
      (leaves.val.map itemEntry) := by
  obtain ⟨h1, h2⟩ := verify_ok.1 h
  intro c
  by_cases hc : c = .allLeaves
  · subst hc; exact all_leaves_ok C h1
  · exact admit_holds C hs h2 _ c hc

/-! ## Completeness -/

/-- The items that the guest reads as the run's own, the reader reads too. -/
theorem pool_is_read {x : RunInput N T D K M} (hp : Passed H h₀ x.journal x.input) {k : ℕ}
    {y : data.Item N T} (hy : x.input.items.val[k]? = some y)
    (hk : x.input.env_proofs.val.length ≤ k) : guest.is_read H y = ok true := by
  have hs := (shape_ok hp.shape).1
  have hlt := (List.getElem?_eq_some_iff.1 hy).1
  by_cases ho : k < x.input.env_proofs.val.length + x.input.opened.val.length
  · have h := hp.opened_on_root
    call at h
    have hm : k - x.input.env_proofs.val.length ≤ Usize.max := by
      have := x.input.items.property; omega
    have h := all_below_ok.1 h (idx _ hm) (by simp; omega)
    call at h
    obtain ⟨n, hn, m, hm, y', hy', hr, -⟩ := h
    rw [add_ok hm, env_len_ok hn, idx_val, Nat.add_sub_cancel' hk, hy, Option.some.injEq] at hy'
    exact hy' ▸ hr
  · have h := hp.own_entries
    call at h
    have hm : k - (x.input.env_proofs.val.length + x.input.opened.val.length) ≤ Usize.max := by
      have := x.input.items.property; omega
    have h := all_below_ok.1 h (idx _ hm) (by simp; omega)
    call at h
    obtain ⟨n, hn, m, hm, y', hy', hr, -⟩ := h
    rw [add_ok hm, context_len_ok hn, idx_val, Nat.add_sub_cancel' (by omega), hy, Option.some.injEq] at hy'
    exact hy' ▸ hr

/-- **The leaves of a public run pass**, against any journal of layer 2 equal to the
run's. -/
theorem leaves_pass (C : Correct H W) {x : RunInput N T D K M} (hp : Passed H h₀ x.journal x.input)
    (hj : W.journal x.journal = W.journal j) (hpub : j.is_public = true) :
    ∃ leaves : Slice (data.Item N T), leaves.val = x.ifaceItems ∧
      verifier.all_leaves H j leaves = ok true := by
  have hall := (iface_ok C hp.iface fun p hp' z hz ↦ (iface_item C hp hp' hz).2.2.entry).2.1
  have hget := filterMap_get (f := fun p : Usize ↦ x.input.items.val[p.val]?) _ hall
  have hlen : x.ifaceItems.length = x.input.iface.val.length := by
    refine Nat.le_antisymm (List.length_filterMap_le _ _) (Nat.le_of_not_lt fun hlt ↦ ?_)
    have h1 := hget x.ifaceItems.length
    obtain ⟨z, hz⟩ := hall _ (List.getElem_mem hlt)
    rw [show (x.input.iface.val.filterMap _)[x.ifaceItems.length]? = none from
      List.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_getElem hlt] at h1
    simp [hz] at h1
  have hp1 : x.journal.is_public = true := (congrArg Journal.isPublic hj).trans hpub
  have hsz : x.journal.size = j.size := usize_ext (congrArg Journal.size hj)
  have hif : x.journal.iface = j.iface := W.digest_inj (congrArg Journal.iface hj)
  have h := hp.iface
  unfold guest.iface at h
  rw [hp1] at h
  simp only [ite_true] at h
  steps at h
  obtain ⟨l, hl, o, ho, h⟩ := h
  have hmax : x.ifaceItems.length ≤ Usize.max := by rw [hlen]; exact x.input.iface.property
  refine ⟨Slice.from x.ifaceItems hmax, by simp, ?_⟩
  have hmap : ∀ {F F' : Type} {I : core.ops.function.Fn F (Usize × Usize) D}
      {I' : core.ops.function.Fn F' (Usize × data.Item N T) D} {f : F} {f' : F'} {u : alloc.vec.Vec D},
      list.map I x.input.iface.deref f = ok u →
      (∀ k p d, I.call f (k, p) = ok d → ∃ z, x.input.items.val[p.val]? = some z ∧ I'.call f' (k, z) = ok d) →
      list.map I' (Slice.from x.ifaceItems hmax) f' = ok u := by
    intro F F' I I' f f' u hu hc
    obtain ⟨h1, h2⟩ := map_ok.1 hu
    refine map_ok.2 ⟨by simpa [hlen] using h1, fun k z hz ↦ ?_⟩
    have hz : x.ifaceItems[k.val]? = some z := by simpa using hz
    rw [RunInput.ifaceItems, hget] at hz
    obtain ⟨p, hp, hz⟩ := Option.bind_eq_some_iff.1 hz
    obtain ⟨d, hd, hcd⟩ := h2 k p (by simpa using hp)
    obtain ⟨z', hz', hcd⟩ := hc _ _ _ hcd
    rw [hz, Option.some.injEq] at hz'
    exact ⟨d, hd, hz' ▸ hcd⟩
  have hread : list.all (verifier.all_leaves.closure.Insts.CoreOpsFunctionFnTupleShared2ItemBool H)
      (Slice.from x.ifaceItems hmax) () = ok true := by
    refine all_ok.2 fun y hy ↦ ?_
    obtain ⟨p, hpm, hz⟩ := List.mem_filterMap.1 (show y ∈ x.ifaceItems by simpa using hy)
    exact pool_is_read hp hz ((shape_ok hp.shape).2 p hpm)
  have hl' : list.map (verifier.all_leaves.closure_1.Insts.CoreOpsFunctionFnPairUsizeShared2ItemClause0_Digest H)
      (Slice.from x.ifaceItems hmax) () = ok l := hmap hl fun k p d h ↦ by
    call at h
    exact h
  have ho' : list.map (verifier.all_leaves.closure_2.Insts.CoreOpsFunctionFnPairUsizeShared2ItemClause0_Digest H)
      (Slice.from x.ifaceItems hmax) () = ok o := hmap ho fun k p d h ↦ by
    call at h
    exact h
  have hc : guest.commits H j l.deref o.deref = ok true := by
    unfold guest.commits at h ⊢
    rwa [← hsz, ← hif]
  unfold verifier.all_leaves
  simp only [hread, hl', ho', Std.bind_ok, ite_true]
  exact hc

/-- **The core's verifier is complete**: if `admit` passes for the journal of a run, `verify`
passes for the run's interface; and that is all that the receipt claims. -/
theorem admit_verifies (C : Correct H W) {Good : Image → Prop} {a : VInput D K} {i : Image}
    {w : Msg} {x : RunInput N T D K M} {h : S} {d : D} {j : data.Journal D K M} (hG : Good i)
    (hr : (coreGuest H W Good).Run i w x (.jr (W.journal j))) (hge : (params H W).GoodEnv (W.journal j).env)
    (hadm : verifier.admit H h v a.now a.lists d j = ok (.Ok ())) :
    ∃ leaves, verifier.verify H h v a.now a.lists d j leaves = ok (.Ok ()) ∧
      claims (params H W) (W.image d) (W.journal j) =
        shownStmts (params H W) (W.journal j).env (leaves.val.map itemEntry) := by
  obtain ⟨hj, h₁, hs₁, hc⟩ := hr.2 hG
  have hj : W.journal x.journal = W.journal j := (Abstract.Msg.jr.inj hj).symm
  have hp := check_ok hc
  obtain ⟨-, -, -, -, hpub, hself, -⟩ := admit_ok.1 hadm
  obtain ⟨leaves, hl, hall⟩ := leaves_pass C hp hj hpub
  refine ⟨leaves, verify_ok.2 ⟨hall, hadm⟩, ?_⟩
  have ho := (out_read C hp).trans hj
  have hself : (out (params H W) (x.read H W)).self = W.image d := by
    rw [ho]; exact congrArg W.image ((C.digest_eq hself).1 rfl)
  rw [hl, ← read_iface (H := H) (W := W), ← ho]
  exact claims_out (by show x.journal.is_public = true; exact (congrArg Journal.isPublic hj).trans hpub)
    hself (by rw [ho]; exact hge)

theorem admits_accepts (C : Correct H W) {Good : Image → Prop} {a : VInput D K} {i : Image}
    {w sigs : Msg} {x : RunInput N T D K M} {J : Journal} (hG : Good i)
    (hr : (coreGuest H W Good).Run i w x (.jr J)) (ha : CoreAdmits H W v a sigs i J) :
    CoreAccepts H W v a (claims (params H W) i J) sigs i J := by
  obtain ⟨hge, h, d, j, hs, hadm, rfl, rfl⟩ := ha
  obtain ⟨leaves, hv, hc⟩ := admit_verifies C hG hr hge hadm
  exact ⟨h, d, j, leaves, hs, hv, rfl, rfl, hc⟩

end MarginCore
