/-
# Sanity: the assumptions about the host can hold

(With unlimited digests. For a real hash, see `Real/Refinement.lean`.)

For any syntax whose names and declarations can be numbered, and any kernels, there is a
host that is correct (`correct`) and says exactly what the messages it is given show
(`host_says`). It fails only for lists too long for the machine. So `core` does not hold just
because no host meets its assumptions. (That the core accepts honest runs is tested, on
the Rust code itself: `core/tests/toy.rs`.)
-/
module

public import MarginCore.Refinement

@[expose] public section

namespace MarginCore.Sanity

open Aeneas Aeneas.Std Result StrandsLean
open margin_core
open MarginModel hiding Input Opening Source
open MarginModel.Formats (DeclForm)

variable {N E T : Type} [DeclForm N E T] [Encodable N] [Encodable T]

/-! ## Ideal hashes: numberings -/

def encEntry (e : Entry (syn N E T)) : ℕ :=
  Encodable.encode (α := N × List N × T × Option T × Bool × List N)
    (e.name, e.aux, e.stmt, e.body, e.isThm, e.axioms)

theorem encEntry_inj : Function.Injective (encEntry (N := N) (E := E) (T := T)) := by
  intro a b h
  have := Encodable.encode_injective h
  simp only [Prod.mk.injEq] at this
  cases a; cases b; simp_all

def encLeaf : Leaf (syn N E T) → ℕ
  | .pub e => 5 * encEntry e
  | .priv s e => 5 * Nat.pair s.id (encEntry e) + 1

theorem encLeaf_mod (l : Leaf (syn N E T)) : encLeaf l % 5 < 3 := by cases l <;> simp [encLeaf]

/-- Leaves, nodes and the empty tree in disjoint residues modulo 5. -/
def tree : HashFn (syn N E T) where
  leaf l := ⟨encLeaf l⟩
  node a b := ⟨5 * Nat.pair a.id b.id + 3⟩
  empty := ⟨4⟩
  leaf_inj a b h := by
    simp only [Hash.mk.injEq] at h
    cases a <;> cases b <;> simp only [encLeaf] at h <;> try omega
    · exact congrArg _ (encEntry_inj (by omega))
    · rename_i s e s' e'
      have := Nat.pair_eq_pair.mp (by omega : Nat.pair s.id (encEntry e) = Nat.pair s'.id (encEntry e'))
      cases s; cases s'
      simp only at this
      rw [this.1, encEntry_inj this.2]
  node_inj {a b c d} h := by
    simp only [Hash.mk.injEq] at h
    have := Nat.pair_eq_pair.mp (by omega : Nat.pair a.id b.id = Nat.pair c.id d.id)
    cases a; cases b; cases c; cases d
    simp_all
  leaf_ne_node l _ _ := by have := encLeaf_mod l; simp only [ne_eq, Hash.mk.injEq]; omega
  empty_ne_node _ _ := by simp only [ne_eq, Hash.mk.injEq]; omega
  empty_ne_leaf l := by have := encLeaf_mod l; simp only [ne_eq, Hash.mk.injEq]; omega

def encUse (u : Hash × Module × Principal) : ℕ := Encodable.encode (u.1.id, u.2.1.id, u.2.2.id)

/-- Digests, kernel IDs and module IDs are those of layer 2. -/
def ideal (Ax : List N) (builtins : List (Decl (syn N E T))) : Ideal N E T Hash Kernel Module where
  digest := id
  kernel := id
  module := id
  digest_inj := Function.injective_id
  module_inj := Function.injective_id
  Ax := Ax
  builtins := builtins
  tree := tree
  leafSalt s k := ⟨Nat.pair s.id k⟩
  nameHash n := ⟨Encodable.encode n⟩
  declHash d := ⟨Encodable.encode d⟩
  envDecl h x a n := ⟨Encodable.encode (h, x.id, a, n)⟩
  envName a b := ⟨Encodable.encode (a.id, b.id)⟩
  envRoot a n b m := ⟨Encodable.encode (a.id, n, b.id, m)⟩
  decl_inj a b h := Encodable.encode_injective (Hash.mk.inj h)
  envDecl_inj {h x a n h' x' a' n'} he := by
    have := Encodable.encode_injective (Hash.mk.inj he)
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1, Hash.id_injective this.2.1, this.2.2⟩
  envName_inj {a b a' b'} he := by
    have := Encodable.encode_injective (Hash.mk.inj he)
    simp only [Prod.mk.injEq] at this
    exact ⟨Hash.id_injective this.1, Hash.id_injective this.2⟩
  envRoot_inj {a n b m a' n' b' m'} he := by
    have := Encodable.encode_injective (Hash.mk.inj he)
    simp only [Prod.mk.injEq] at this
    exact ⟨Hash.id_injective this.1, this.2.1, Hash.id_injective this.2.2.1, this.2.2.2⟩
  useLt a b := encUse a < encUse b
  useLt_trans := lt_trans
  useLt_irrefl _ := lt_irrefl _

/-! ## The host -/

/-- A list as a vector, if it fits. -/
def vec {α : Type} (l : List α) : Result (alloc.vec.Vec α) :=
  if h : l.length ≤ Usize.max then ok ⟨Slice.from l h⟩ else fail .panic

theorem vec_ok {α : Type} {l : List α} {v : alloc.vec.Vec α} (h : vec l = ok v) : v.val = l := by
  unfold vec at h
  split at h
  · rw [← ok_eq_ok.1 h]; simp [alloc.vec.Vec.val]
  · simp at h

open Classical in
/-- The host whose value is the messages it was given. -/
noncomputable def host (W : Ideal N E T Hash Kernel Module)
    (accepts : Kernel → Slice (data.Item N T) → Slice (data.Own N T Hash) → Bool) :
    host.Host Msg N T Hash Kernel Module where
  coremarkerCopyInst := ⟨⟨fun x ↦ ok x, fun _ x ↦ ok x⟩⟩
  name_eq a b := ok (decide (a = b))
  name_lt a b := ok (decide (Encodable.encode a < Encodable.encode b))
  key d := ok (DeclForm.key d)
  names d := vec (DeclForm.names d)
  refs d := vec (DeclForm.refs d)
  is_entry d e := ok (decide (e = DeclForm.entry d))
  is_statement d := ok (DeclForm.isStmt d)
  is_safe d := ok (DeclForm.safe d)
  is_module_kind d := ok (!DeclForm.assumed d && DeclForm.safe d)
  allowed_axioms := vec W.Ax
  builtin_names := vec (W.builtins.flatMap (·.names))
  digest_eq a b := ok (decide (a = b))
  digest_lt a b := ok (decide (W.digest a < W.digest b))
  hash_empty := ok W.tree.empty
  hash_node a b := ok (W.tree.node a b)
  hash_name n := ok (W.nameHash n)
  hash_leaf_salt s i := ok (W.leafSalt s i.val)
  hash_leaf_order s n := ok (W.tree.node s n)
  hash_private_leaf s d a := ok (W.tree.leaf (.priv s (entryOf d a.val)))
  hash_public_leaf d a := ok (W.tree.leaf (.pub (entryOf d a.val)))
  hash_env_decl d a n := ok (W.envDecl (DeclForm.header d) (W.declHash d) a.val n.val)
  hash_env_statement h x a n := ok (W.envDecl h x a.val n.val)
  hash_env_name a b := ok (W.envName a b)
  hash_env_root a n b m := ok (W.envRoot a n.val b m.val)
  kernel_eq a b := ok (decide (a = b))
  kernel_accepts k c o := ok (accepts k c o)
  module_eq a b := ok (decide (a = b))
  use_lt a b := ok (decide (W.useLt (W.use a) (W.use b)))
  receipt w j := ok (decide (Msg.zk (W.image j.self_id) (.jr (W.journal j)) ⊏ w))
  approved w o p j := ok (decide (Msg.sig (W.principal o) (approval (purpose p) (W.journal j)) ⊏ w))
  lists_signed w k l := ok (decide (Msg.sig (W.principal k) (.lists (W.lists l)) ⊏ w))

variable (Ax : List N) (builtins : List (Decl (syn N E T)))
  (accepts : Kernel → Slice (data.Item N T) → Slice (data.Own N T Hash) → Bool)

/-- **A host that is correct.** -/
theorem correct : Correct (host (ideal (E := E) Ax builtins) accepts) (ideal Ax builtins) where
  name_eq h := by rw [← ok_eq_ok.1 h]; simp
  key h := (ok_eq_ok.1 h).symm
  names h := vec_ok h
  refs h n := by rw [vec_ok h]
  is_entry h := by simpa [host] using h
  is_statement h := by simpa [host] using h
  is_safe h := by simpa [host] using h
  is_module_kind h := by simpa [host] using h
  allowed_axioms h := vec_ok h
  builtin_names h d hd n hn := by rw [vec_ok h]; exact List.mem_flatMap.2 ⟨d, hd, hn⟩
  digest_eq h := by rw [← ok_eq_ok.1 h]; simp
  digest_lt h := by simpa [host] using h
  hash_empty h := (ok_eq_ok.1 h).symm
  hash_node h := (ok_eq_ok.1 h).symm
  hash_name h := (ok_eq_ok.1 h).symm
  hash_leaf_salt h := (ok_eq_ok.1 h).symm
  hash_private_leaf h _ := (ok_eq_ok.1 h).symm
  hash_public_leaf h _ := (ok_eq_ok.1 h).symm
  hash_env_decl h := (ok_eq_ok.1 h).symm
  hash_env_statement h := (ok_eq_ok.1 h).symm
  hash_env_name h := (ok_eq_ok.1 h).symm
  hash_env_root h := (ok_eq_ok.1 h).symm
  kernel_eq h := by rw [← ok_eq_ok.1 h]; simp
  module_eq h := by rw [← ok_eq_ok.1 h]; simp
  use_lt h := by simpa [host] using h

/-- **It says what its messages show.** -/
theorem host_says (w : Msg) : Says (host (ideal (E := E) Ax builtins) accepts) (ideal Ax builtins) w w where
  receipt h := by simpa [host] using h
  approved h := by simpa [host] using h
  lists_signed h := by simpa [host] using h

/-- **Trust lists can be correct** (A6): for any configuration that pins nothing, if the
list key signed nothing yet. -/
theorem trusted_lists {Good : Image → Prop} {GoodEnv : Hash → Prop} {V : Policy}
    (h1 : V.pinnedImages = []) (h2 : V.pinnedEnvs = []) :
    TrustedLists (fun _ ↦ False) (fun _ _ ↦ False) Good GoodEnv V :=
  ⟨by simp [ListOK, h1, h2], fun _ ↦ ⟨id, fun _ h ↦ h.elim⟩⟩

end MarginCore.Sanity
