/-
# Refinement 3: the verifier

What the verifier checks, one check at a time (`VCheck.holds`), and the trust lists it
relies on (assumption A4, `TrustedLists`). In the abstract protocol, the verifier must
trust only good images; `Proofs/Verifier.lean` proves that these checks do
(`trusted_ok`).
-/
module

public import MarginModel.Protocol.Guest

@[expose] public section

namespace MarginModel

open StrandsLean

variable {σ : Syntax}

/-! ## What the verifier checks -/

/-- A verifier's configuration: Margin's list key; whether it uses the signed manifest
(not with `--recheck`); its pinned entries, which its operator recomputed (a rebuilt
image, a re-exported environment) and which it trusts without a signature; the lowest
list `sequence` it accepts; its kernel policy (allow-list clauses: a journal passes if,
for every clause, it lists at least one kernel of that clause; `[[a], [b]]` requires both
`a` and `b`, `[[a, b]]` either); the same over the checkers of the environment
(`env_require`); and the format version it checks the receipt against. -/
structure Policy where
  listKey : Principal
  useManifest : Bool := true
  pinnedImages : List ImageEntry := []
  pinnedEnvs : List EnvEntry := []
  minSeq : ℕ
  require : List (List Kernel)
  envRequire : List (List Kernel)
  format : ℕ

/-- The image entries the verifier trusts: its pinned ones, then, if it uses the
manifest, the manifest's for the images it did not pin (a pinned entry replaces the
manifest's, so one image has one trusted entry). -/
def Policy.images (V : Policy) (L : TrustLists) : List ImageEntry :=
  V.pinnedImages ++
    if V.useManifest then L.checkers.filter (·.image ∉ V.pinnedImages.map (·.image)) else []

/-- The environment entries the verifier trusts, as `Policy.images`. -/
def Policy.envs (V : Policy) (L : TrustLists) : List EnvEntry :=
  V.pinnedEnvs ++
    if V.useManifest then L.envs.filter (·.root ∉ V.pinnedEnvs.map (·.root)) else []

/-- The checks of the verifier, in the order of `docs/protocol.md`, "Verification". -/
inductive VCheck where
  | configOK | listsOK | signed | recent | imageListed | isPublic | selfId | kernelsListed | policy | envListed
  | formats | allLeaves
  deriving DecidableEq

/-- What each check requires: trust lists `L`, signatures `sigs` on them, the receipt
`zk i (jr J)`, and the published leaves `shown`. -/
def VCheck.holds (P : Params σ) (V : Policy) (L : TrustLists) (sigs : Msg) (i : Image)
    (J : Journal) (shown : List (Entry σ)) : VCheck → Prop
  -- 1. The configuration is usable: a policy without empty clauses. 2. The manifest (if
  -- used) and the pinned entries each name each image and environment once.
  | .configOK => V.require ≠ [] ∧ (∀ c ∈ V.require, c ≠ []) ∧
      V.envRequire ≠ [] ∧ ∀ c ∈ V.envRequire, c ≠ []
  | .listsOK => (V.useManifest = true →
        (L.checkers.map (·.image)).Nodup ∧ (L.envs.map (·.root)).Nodup) ∧
      (V.pinnedImages.map (·.image)).Nodup ∧ (V.pinnedEnvs.map (·.root)).Nodup
  -- 3. If the verifier uses the manifest, Margin's list key signed it, and 4. it is
  -- recent enough. (5. `receiptOK` is A1: the receipt is the term `zk i (jr J)`.)
  | .signed => V.useManifest = true → Msg.sig V.listKey (.lists L) ⊏ sigs
  | .recent => V.useManifest = true → V.minSeq ≤ L.sequence
  -- 6. A trusted entry has image `i`, not revoked; no entry of `L` or pinned entry revokes
  -- `i` (`L` counts even unsigned: a revocation can only refuse). 7. `J` is public.
  -- 8. `J.self_id` is `i`.
  | .imageListed => (∃ c ∈ V.images L, c.image = i ∧ c.status ≠ .revoked) ∧
      ∀ c ∈ V.pinnedImages ++ L.checkers, c.image = i → c.status ≠ .revoked
  | .isPublic => J.isPublic = true
  | .selfId => J.self = i
  -- 9. A trusted entry lists every kernel of `J` for `i`. 10. The kernel policy.
  | .kernelsListed => ∀ k ∈ J.kernels, ∃ c ∈ V.images L, c.image = i ∧ c.status ≠ .revoked ∧
      k ∈ c.kernels
  | .policy => ∀ c ∈ V.require, ∃ k ∈ c, k ∈ J.kernels
  -- 11. A trusted entry has the environment, not revoked, checked by checkers that meet
  -- `env_require`; no entry revokes it (as in 6).
  | .envListed => (∃ e ∈ V.envs L, e.root = J.env ∧ e.status ≠ .revoked ∧
      ∀ c ∈ V.envRequire, ∃ k ∈ c, k ∈ e.checkedBy) ∧
      ∀ e ∈ V.pinnedEnvs ++ L.envs, e.root = J.env → e.status ≠ .revoked
  -- 12. The trusted entries of the image and of the environment are of the verifier's
  -- version.
  | .formats => (∀ c ∈ V.images L, c.image = i → c.format = V.format) ∧
      ∀ e ∈ V.envs L, e.root = J.env → e.format = V.format
  -- 13. These are all the leaves: the tree of the leaves, in order, has root `J.iface`.
  -- (The real tree is RFC 9162's over `J.iface_size` leaves sorted by name hash; its root
  -- is injective for a fixed count, `Formats.root_inj`.)
  | .allLeaves => P.H.root (Tree.ofList (shown.map .pub)) = J.iface

/-- The verifier accepts: every check holds. -/
def VAccepts (P : Params σ) (V : Policy) (L : TrustLists) (sigs : Msg) (i : Image) (J : Journal)
    (shown : List (Entry σ)) : Prop :=
  ∀ c : VCheck, c.holds P V L sigs i J shown

/-- The verifier checks the properties need. The others (`configOK`, `listsOK`, `recent`,
`kernelsListed`) are not needed: `Properties.lean` proves the properties for a verifier
that skips them. (`configOK` makes the policies meaningful. `listsOK` makes a revocation mean one thing to every verifier: with
an image listed twice, `accepted` and `revoked`, soundness still rests on A4.) -/
abbrev VCheck.Needed (c : VCheck) : Prop :=
  c ∉ [VCheck.configOK, .listsOK, .recent, .kernelsListed]

/-- **Assumption A4 (correct lists),** as a verifier of format version `f` relies on it:
every image listed for `f` and not revoked is a build of Margin's guest, and every
environment root listed for `f` and not revoked is a correct environment.

The model is the part of the protocol of one version: `P`, `Good` and `GoodEnv` are those
of version `f`. Entries of other versions are correct for their own version, which this
version's guest does not implement: A4 tells a verifier of `f` nothing about them, and
`formats` refuses them. -/
def ListOK (Good : Image → Prop) (GoodEnv : Hash → Prop) (f : ℕ) (L : TrustLists) : Prop :=
  (∀ c ∈ L.checkers, c.status ≠ .revoked → c.format = f → Good c.image) ∧
  ∀ e ∈ L.envs, e.status ≠ .revoked → e.format = f → GoodEnv e.root

/-- **Assumption A4 (trust lists),** for verifier configuration `V`: its pinned entries
are correct (its operator recomputed them); and, if it uses the manifest, Margin's list
key is not compromised and signs only correct lists. -/
def TrustedLists (KP : Principal → Prop) (Ap : Principal → Msg → Prop) (Good : Image → Prop)
    (GoodEnv : Hash → Prop)
    (V : Policy) : Prop :=
  ListOK Good GoodEnv V.format ⟨0, 0, V.pinnedImages, V.pinnedEnvs⟩ ∧
  (V.useManifest = true → ¬ KP V.listKey ∧
    ∀ L, Ap V.listKey (.lists L) → ListOK Good GoodEnv V.format L)

end MarginModel
