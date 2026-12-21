/-
# Layer 4, part 2: the core, as layer 2 reads it

What the values of the Rust core stand for in layer 2 (`Spec/`), and the guest and the
verifier it makes.

* `params`: layer 2's parameters. A kernel accepts what the host's `kernel_accepts`
  accepts; a correct environment is the root of a well-formed one (`Env.WellFormed`); the
  commitment is the Merkle tree.
* `RunInput.read`: the private input of a run of the core, as one of layer 2.
* `coreGuest`: the guest whose good images run `guest::check`.
* `Ideal.policy`, `CoreAccepts`: the verifier that runs `verifier::verify`.
-/
module

public import MarginCore.Host

@[expose] public section

namespace MarginCore

open Aeneas Aeneas.Std Result StrandsLean
open MarginModel hiding Input Opening Source
open MarginModel.Formats (DeclForm)
open margin_core

variable {N E T S D K M : Type} [DeclForm N E T]

/-! ## Environments -/

/-- An environment declaration: in full, with its axioms and the names it defines. -/
structure EnvItem (N T : Type) where
  full : T
  axioms : List N
  names : List N

/-- An environment: its declarations, and the leaves of its name tree. -/
structure Env (N T : Type) where
  decls : List (EnvItem N T)
  nameLeaves : List (Hash × Hash)

/-- The root of the tree of RFC 9162 over leaf hashes `l`. -/
def treeRoot (W : Ideal N E T D K M) (l : List Hash) : Hash :=
  if _ : l.length ≤ 1 then l.head?.getD W.tree.empty
  else W.tree.node (treeRoot W (l.take (Formats.split l.length)))
    (treeRoot W (l.drop (Formats.split l.length)))
termination_by l.length
decreasing_by
  all_goals
    have h1 := Formats.split_pos l.length
    have h2 := Formats.split_lt (n := l.length) (by omega)
    simp only [List.length_take, List.length_drop]
    omega

/-- The root that commits environment `C`. -/
def Env.root (W : Ideal N E T D K M) (C : Env N T) : Hash :=
  W.envRoot
    (treeRoot W (C.decls.map fun d ↦
      W.envDecl (DeclForm.header d.full) (W.declHash d.full) d.axioms d.names)) C.decls.length
    (treeRoot W (C.nameLeaves.map fun p ↦ W.envName p.1 p.2)) C.nameLeaves.length

/-- **An environment is well formed** (A6: envbuild makes only such ones): no name is
defined twice; and its name tree is strictly sorted and has every name it defines. -/
structure Env.WellFormed (W : Ideal N E T D K M) (C : Env N T) : Prop where
  names_once : (C.decls.flatMap (·.names)).Nodup
  sorted : (C.nameLeaves.map Prod.fst).Pairwise (· < ·)
  complete : ∀ d ∈ C.decls, ∀ n ∈ d.names, W.nameHash n ∈ C.nameLeaves.map Prod.fst

/-! ## Layer 2's parameters -/

open Classical in
/-- **Layer 2's parameters, for host `H`.** -/
noncomputable def params (H : host.Host S N T D K M) (W : Ideal N E T D K M) :
    Params (syn N E T) where
  Accepts k ctx user := ∃ (k' : K) (context : Slice (data.Item N T)) (own : Slice (data.Own N T D)),
    H.kernel_accepts k' context own = ok true ∧ k = W.kernel k' ∧
    ctx = context.val.map itemEntry ∧
    user.Forall₂ (fun d w ↦ ∃ ax, d = declOf w.full (DeclForm.names w.full) ax) own.val
  Ax := W.Ax
  builtins := W.builtins
  GoodEnv e := ∃ C : Env N T, C.WellFormed W ∧ C.root W = e
  envDecl e n :=
    if h : ∃ C : Env N T, C.WellFormed W ∧ C.root W = e then
      (h.choose.decls.find? (n ∈ ·.names)).map fun d ↦ declOf d.full d.names d.axioms
    else none
  C := merkle W.tree
  leafSalt m k := W.leafSalt ⟨m⟩ k
  arrange l := if h : ∃ s : List _, s.Pairwise W.useLt ∧ ∀ u, u ∈ s ↔ u ∈ l then h.choose else l
  mem_arrange {l u} := by
    split
    · next h => exact h.choose_spec.2 u
    · rfl

/-! ## Runs -/

/-- The private input of a run of the core: the journal it proposes, and the rest. -/
structure RunInput (N T D K M : Type) where
  journal : data.Journal D K M
  input : data.Input N T D K M

namespace RunInput

variable (H : host.Host S N T D K M) (W : Ideal N E T D K M) (x : RunInput N T D K M)

/-- The items that are the environment's; the opened ones and the module's; the module's. -/
def envItems : List (data.Item N T) := x.input.items.val.take x.input.env_proofs.val.length
def poolItems : List (data.Item N T) := x.input.items.val.drop x.input.env_proofs.val.length
def ownItems : List (data.Item N T) := x.poolItems.drop x.input.opened.val.length

open Classical in
/-- A source of opened item `y`: the dependency's journal, the salt, and a proof that the
leaf is in the dependency's interface, if there is one. -/
noncomputable def source (y : data.Item N T) (s : data.Source D) :
    MarginModel.Source (params H W) :=
  let dep := W.journal (x.input.deps.val[s.dep.val]?.getD x.journal)
  { dep
    salt := W.digest s.salt
    proof := if h : ∃ p, W.tree.climb p (W.tree.leaf (.priv (W.digest s.salt) (itemEntry y))) =
      dep.iface then h.choose else [] }

/-- **The input of a run of the core, as one of layer 2.** An environment item given as a
statement form stands for the environment's declaration of its name. -/
noncomputable def read : MarginModel.Input (params H W) where
  self := W.image x.journal.self_id
  env := W.digest x.journal.env
  envOpened := x.envItems.map fun y ↦
    ((params H W).envDecl (W.digest x.journal.env) (DeclForm.key y.decl)).getD
      (declOf y.decl y.names.val y.axioms.val)
  stmtOnly := (x.envItems.zip x.input.env_proofs.val).filterMap fun (y, p) ↦
    p.full.map fun _ ↦ DeclForm.key y.decl
  deps := x.input.deps.val.map W.journal
  opened := (x.poolItems.zip x.input.opened.val).map fun (y, l) ↦
    { entry := itemEntry y, sources := l.val.map (x.source H W y) }
  user := (x.ownItems.zip x.input.own.val).map fun (y, w) ↦ declOf w.full y.names.val y.axioms.val
  kernels := x.journal.kernels.val.map W.kernel
  exports := x.input.exports.val
  iface := x.input.iface.val.filterMap fun p ↦ x.input.items.val[p.val]?.map itemEntry
  owner := W.principal x.journal.owner
  module := W.module x.journal.module
  isPublic := x.journal.is_public
  salt := (W.digest x.input.salt).id

end RunInput

/-- **The guest of the core**: a good image commits journal `j` only if `guest::check`
passes, with a host that says only what the witness shows. -/
def coreGuest (H : host.Host S N T D K M) (W : Ideal N E T D K M) (Good : Image → Prop) :
    Guest (RunInput N T D K M) where
  Run i w x j := Plain j ∧ (Good i → j = .jr (W.journal x.journal) ∧
    ∃ h : S, Says H W h w ∧ guest.check H h x.journal x.input = ok (.Ok ()))
  deps x := x.input.deps.val.map W.journal
  run_plain h := h.1

/-! ## The verifier -/

/-- A verifier's configuration in the core, as one of layer 2. -/
def Ideal.policy (W : Ideal N E T D K M) (v : data.Policy D K) : Policy where
  listKey := W.principal v.list_key
  useManifest := v.use_lists
  pinnedImages := v.pinned_images.val.map W.imageEntry
  pinnedEnvs := v.pinned_envs.val.map W.envEntry
  minSeq := v.min_sequence.val
  require := v.require.val.map fun c ↦ c.val.map W.kernel
  envRequire := v.env_require.val.map fun c ↦ c.val.map W.kernel
  format := v.format.val

/-- What a verifier of the core reads besides the receipt: the time, and trust lists. -/
structure VInput (D K : Type) where
  now : Std.U64
  lists : data.TrustLists D K

/-- **The verifier of the core**, with configuration `v`: it accepts receipts for which
`verifier::verify` passes, with a host that says only what it received; `stmts` are the
published leaves, read as a reader reads them. -/
def CoreAccepts (H : host.Host S N T D K M) (W : Ideal N E T D K M) (v : data.Policy D K)
    (a : VInput D K) (stmts : List (kernels (params H W)).Stmt) (sigs : Msg) (i : Image)
    (J : Journal) : Prop :=
  ∃ (h : S) (d : D) (j : data.Journal D K M) (leaves : Slice (data.Item N T)), Says H W h sigs ∧
    verifier.verify H h v a.now a.lists d j leaves = ok (.Ok ()) ∧ i = W.image d ∧
    J = W.journal j ∧ stmts = shownStmts (params H W) J.env (leaves.val.map itemEntry)

/-- The verifier of the core admits a receipt: the environment is correct, and every
check passes but the one that looks at the leaves (`verifier::admit`). -/
def CoreAdmits (H : host.Host S N T D K M) (W : Ideal N E T D K M) (v : data.Policy D K)
    (a : VInput D K) (sigs : Msg) (i : Image) (J : Journal) : Prop :=
  (params H W).GoodEnv J.env ∧ ∃ (h : S) (d : D) (j : data.Journal D K M), Says H W h sigs ∧
    verifier.admit H h v a.now a.lists d j = ok (.Ok ()) ∧ i = W.image d ∧ J = W.journal j

end MarginCore
