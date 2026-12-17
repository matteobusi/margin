/-
# Formats: the private input of a run

What the prover gives the guest (`docs/protocol.md`, "Run"). Only the prover makes it and
only the guest of the same image reads it, so its bytes are no trust boundary: every
check is on the parsed values, and a prover that gives other bytes only fails the run.
It is fixed here so that the prover and the guest agree, and as the refinement target
for the guest's parser (which must accept exactly these encodings: `Codec Input`).

Dependencies are given by their journals: the prover adds each dependency's receipt to
the run as an assumption, and the guest checks it with `env::verify(self_id, CE(J_dep))`.
-/
import MarginModel.Formats.Journal

namespace MarginModel.Formats

/-- An approval: the signer's ML-DSA-87 public key (2592 bytes; its owner ID is
`ownerId pk`) and its signature (4627 bytes) on `approvalMsg`. -/
structure Approval where
  pk : Fixed 2592
  sig : Fixed 4627

instance : Codec Approval where
  enc a := enc a.pk ++ enc a.sig
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl⟩ := h; simp

/-- A dependency: its journal; and, if its owner is not the run's, that owner's `cite`
approval of it. -/
structure Dep where
  journal : Journal
  cite : Option Approval

instance : Codec Dep where
  enc d := enc d.journal ++ enc d.cite
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl⟩ := h; simp

/-- Where a declaration is opened from: the dependency's index in `deps`, the leaf's salt
and its audit path in that dependency's interface. -/
structure Source where
  dep : ℕ
  salt : Digest
  path : AuditPath

instance : Codec Source where
  enc s := enc s.dep ++ enc s.salt ++ enc s.path
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp

/-- A dependency opening, as the run receives it: `entry(d)` and `ax(d)` once, and a
source for each dependency it is opened from (a diamond has several). Each source with
the entry and axioms is a `DepOpening`. -/
structure Opened (N D : Type) where
  entry : D
  axioms : List N
  sources : List Source

instance {N D : Type} [Codec N] [Codec D] : Codec (Opened N D) where
  enc o := enc o.entry ++ enc o.axioms ++ enc o.sources
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp

/-- The private input of a run, in the order of its fields.

* `selfId`: the image required of the dependencies (`self_id`);
* the environment: `env_root`, then the roots and sizes of its two trees (checked against
  `env_root`), the environment openings, and one absence proof (`lo`, `hi`) for each name
  the module's declarations define, in the order of `user` and of `names(d)`; and, for
  each environment opening in order, the auxiliary recursors of a nested block that the
  run needs (which the guest does not compute), each with its name-tree leaf, `[]`
  otherwise. A leaf shows a name is the block's, not that the list is complete: the
  guest refuses a declaration that mentions a name it cannot resolve (`axiomsOK`);
* `deps` (distinct journals; `cite` present exactly when the dependency's owner is not
  `owner`), then the dependency openings, in the order the kernels receive them (each
  source's `dep` an index into `deps`);
* `user`: the module's declarations, in dependency order;
* `kernels`: the kernels to run;
* `exports`: names the module's declarations define, no duplicates; the guest computes
  the interface, their cone, and sorts it by name hash;
* `isPublic`, `owner`, `module`, `note`;
* `salt`: in a module run, 32 fresh random bytes; `none` in a final run;
* `publish`: in a final run, the owner's `publish` approval of this run's journal, which
  the prover computes before the run; `none` in a module run. -/
structure Input (N D : Type) where
  selfId : Digest
  envRoot : Digest
  declRoot : Digest
  declCount : ℕ
  nameRoot : Digest
  nameCount : ℕ
  envOpened : List (EnvOpening N D)
  nestedNames : List (List (N × NameLeaf))
  absent : List (Option NameLeaf × Option NameLeaf)
  deps : List Dep
  opened : List (Opened N D)
  user : List D
  kernels : List KernelId
  exports : List N
  isPublic : Bool
  owner : Digest
  module : String
  note : String
  salt : Option Digest
  publish : Option Approval

instance {N D : Type} [Codec N] [Codec D] : Codec (Input N D) where
  enc i := enc i.selfId ++ enc i.envRoot ++ enc i.declRoot ++ enc i.declCount ++
    enc i.nameRoot ++ enc i.nameCount ++ enc i.envOpened ++ enc i.nestedNames ++ enc i.absent ++ enc i.deps ++
    enc i.opened ++ enc i.user ++ enc i.kernels ++ enc i.exports ++ enc i.isPublic ++
    enc i.owner ++ enc i.module ++ enc i.note ++ enc i.salt ++ enc i.publish
  unamb {a a' r r'} h := by
    cases a; cases a'; peel
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩ := h
    simp

/-- A canonical input: `kernels` strictly sorted, axiom sets as committed, distinct
dependencies, exports and sources. (That `cite` is present exactly when the owner differs
is a check, `depApprovals`.) -/
def Input.Canonical {N D : Type} [Codec N] (i : Input N D) : Prop :=
  StrictlySorted enc i.kernels ∧ (i.deps.map (·.journal)).Nodup ∧ i.exports.Nodup ∧
  (∀ o ∈ i.envOpened, StrictlySorted enc o.axioms) ∧
  ∀ o ∈ i.opened, StrictlySorted enc o.axioms ∧ (o.sources.map (·.dep)).Nodup

/-! ## What travels outside a run -/

/-- What an owner gives a citer: the module's journal, its receipt (RISC Zero's bytes, as
the image's release serializes them), the owner's `cite` approval, and the openings. -/
structure Citation (N D : Type) where
  journal : Journal
  receipt : Bytes
  cite : Approval
  openings : List (DepOpening N D)

instance {N D : Type} [Codec N] [Codec D] : Codec (Citation N D) where
  enc c := enc c.journal ++ enc c.receipt ++ enc c.cite ++ enc c.openings
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; simp

/-- What the verifier gets, besides the receipt and `CE(list PubLeaf)`, to mark names: the
environment's tree roots and sizes (checked against `env_root`) and the name tree's leaves,
`(name_hash(n), name_hash(key(d)))`, in order (checked against `name_root`). -/
structure EnvNames where
  declRoot : Digest
  declCount : ℕ
  nameRoot : Digest
  nameCount : ℕ
  names : List (Digest × Digest)

instance : Codec EnvNames where
  enc e := enc e.declRoot ++ enc e.declCount ++ enc e.nameRoot ++ enc e.nameCount ++
    enc e.names
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; simp

end MarginModel.Formats
