/-
# Algorithms: the verifier

Layer 2 of the model. `Protocol.lean` (layer 1) says what an accepted receipt satisfies
(`VAccepts`: every `VCheck` holds). Here is how a verifier decides it: the steps it runs,
on what it actually receives, as a function that can be run.

What it receives:
* the hash of names `nh` (layer 1 has none: it orders nothing), by which leaves are
  sorted and the trust lists list axioms;
* its configuration `V` (`Policy`), and the current time `now`;
* the manifest `L` and the signature file: a list of signatures (`sigs`) (without the
  manifest, `V.useManifest` is false, and neither is used);
* the receipt of image `i` with journal `J`;
* the published leaves `shown`.

`verify` runs the checks in the order of `docs/protocol.md`, "Verification", and returns
the first that fails, or `none`. It checks more than layer 1 needs, as the spec does: that
the lists have not expired, that the image entry's axioms are the version's `Ax`, and that
the leaves are as many as the journal says, in strictly increasing name-hash order (in the
formats: name hash).

Results:
* `verify_sound`: if `verify` returns `none`, the verifier of layer 1 accepts (the
  signature file, as one message, `sigsMsg sigs`);
* `verify_accepted`: so every property of `Properties.verifier_sound` holds for it.
-/
module

public import MarginModel.Properties
public import MarginModel.Algorithms.Merkle

@[expose] public section

namespace MarginModel.Algorithms

open MarginModel StrandsLean

variable {σ : Syntax}

/-- The signature file, as the one message layer 1's verifier receives. -/
def sigsMsg : List Msg → Msg
  | [] => .τ
  | m :: ms => .pair m (sigsMsg ms)

/-- One step: whether check `c` passes. -/
def vcheck (P : Params σ) (nh : σ.Name → Hash) (V : Policy) (now : ℕ) (L : TrustLists) (sigs : List Msg) (i : Image)
    (J : Journal) (shown : List (Entry σ)) : VCheck → Bool
  -- The configuration is usable; the manifest and the pinned entries each name each
  -- image and environment once.
  | .configOK => V.require ≠ [] ∧ V.require.all (· ≠ []) ∧
      V.envRequire ≠ [] ∧ V.envRequire.all (· ≠ [])
  | .listsOK => (V.useManifest → (L.checkers.map (·.image)).Nodup ∧ (L.envs.map (·.root)).Nodup) ∧
      (V.pinnedImages.map (·.image)).Nodup ∧ (V.pinnedEnvs.map (·.root)).Nodup
  -- The manifest, if used: signed by Margin's list key, recent enough, not expired.
  | .signed => V.useManifest → Msg.sig V.listKey (.lists L) ∈ sigs
  | .recent => V.useManifest → V.minSeq ≤ L.sequence ∧ now < L.notAfter
  -- The image: trusted and not revoked, and revoked nowhere; the journal is its own and
  -- public.
  | .imageListed => ((V.images L).any fun c ↦ c.image = i ∧ c.status ≠ .revoked) ∧
      (V.pinnedImages ++ L.checkers).all fun c ↦ c.image = i → c.status ≠ .revoked
  | .isPublic => J.isPublic
  | .selfId => J.self = i
  -- The kernels: each listed for the image; the policy's clauses each met.
  | .kernelsListed => J.kernels.all fun k ↦
      (V.images L).any fun c ↦ c.image = i ∧ c.status ≠ .revoked ∧ k ∈ c.kernels
  | .policy => V.require.all fun c ↦ c.any (· ∈ J.kernels)
  -- The environment: listed and not revoked. Image and environment of the verifier's
  -- version; the image built with the version's axioms.
  | .envListed => ((V.envs L).any fun e ↦ e.root = J.env ∧ e.status ≠ .revoked ∧
      V.envRequire.all fun c ↦ c.any (· ∈ e.checkedBy)) ∧
      (V.pinnedEnvs ++ L.envs).all fun e ↦ e.root = J.env → e.status ≠ .revoked
  | .formats => ((V.images L).all fun c ↦ c.image = i → c.format = V.format ∧ c.axioms = P.Ax.map nh) ∧
      (V.envs L).all fun e ↦ e.root = J.env → e.format = V.format
  -- The leaves: as many as the journal says, in strictly increasing name-hash order; their
  -- commitment is the journal's.
  | .allLeaves => shown.length = J.size ∧ shown.Pairwise (nh ·.name < nh ·.name) ∧
      P.C.commit (shown.map .pub) = J.iface

/-- The checks, in order. -/
def vchecks : List VCheck :=
  [.configOK, .listsOK, .signed, .recent, .imageListed, .isPublic, .selfId, .kernelsListed, .policy, .envListed,
    .formats, .allLeaves]

/-- **The verifier**: the first check that fails, or `none` (accept). -/
def verify (P : Params σ) (nh : σ.Name → Hash) (V : Policy) (now : ℕ) (L : TrustLists) (sigs : List Msg) (i : Image)
    (J : Journal) (shown : List (Entry σ)) : Option VCheck :=
  vchecks.find? fun c ↦ !vcheck P nh V now L sigs i J shown c

/-! ## Refinement -/

theorem mem_vchecks (c : VCheck) : c ∈ vchecks := by cases c <;> decide

theorem subterm_sigsMsg {m : Msg} : ∀ {sigs : List Msg}, m ∈ sigs → m ⊏ sigsMsg sigs
  | _ :: _, .head _ => Or.inr (Or.inl (by cases m <;> simp [Subterm]))
  | _ :: _, .tail _ h => Or.inr (Or.inr (subterm_sigsMsg h))

/-- Each step decides its check of layer 1. -/
theorem vcheck_sound {P : Params σ} {nh : σ.Name → Hash} {V now L sigs i J shown} {c : VCheck}
    (h : vcheck P nh V now L sigs i J shown c = true) : c.holds P V L (sigsMsg sigs) i J shown := by
  cases c <;> simp_all [vcheck, VCheck.holds]
  case signed => exact fun hu ↦ subterm_sigsMsg ((h.resolve_left (by simp [hu])))
  case recent => exact fun hu ↦ (h.resolve_left (by simp [hu])).1
  case listsOK => exact fun hu ↦ h.1.resolve_left (by simp [hu])
  case imageListed =>
    rintro c (hc | hc) rfl
    · exact (h.2.1 c hc).resolve_left (by simp)
    · exact (h.2.2 c hc).resolve_left (by simp)
  case envListed =>
    rintro e (he | he) hr
    · exact (h.2.1 e he).resolve_left (not_not.2 hr)
    · exact (h.2.2 e he).resolve_left (not_not.2 hr)
  case formats =>
    exact ⟨fun c hc hi ↦ ((h.1 c hc).resolve_left (not_not.2 hi)).1,
      fun e he hr ↦ (h.2 e he).resolve_left (not_not.2 hr)⟩

/-- **Refinement**: if `verify` accepts, layer 1's verifier accepts. -/
theorem verify_sound {P : Params σ} {nh : σ.Name → Hash} {V now L sigs i J shown}
    (h : verify P nh V now L sigs i J shown = none) : VAccepts P V L (sigsMsg sigs) i J shown :=
  fun c ↦ vcheck_sound (by simpa using List.find?_eq_none.1 h c (mem_vchecks c))

/-- **The properties hold for the algorithm**: a receipt and signature file that `verify`
accepts give everything `Properties.verifier_sound` gives. -/
theorem verify_accepted {P : Params σ} {nh : σ.Name → Hash} {Good : Image → Prop} {GoodEnv : Hash → Prop} {KP : Principal → Prop} {Ap : Principal → Msg → Prop}
    {B : Bundle Strand} (hE : Execution (guest P Good) KP Ap B) (V : Policy)
    (lists : TrustedLists KP Ap Good GoodEnv V) (now : ℕ) (L : TrustLists) (sigs : List Msg)
    (i : Image) (J : Journal) (shown : List (Entry σ)) (received : Received B (sigsMsg sigs) i J)
    (h : verify P nh V now L sigs i J shown = none) :
    Accepted P Good GoodEnv KP Ap V i J shown :=
  Properties.verifier_sound hE V lists L (sigsMsg sigs) i J shown received (verify_sound h)

end MarginModel.Algorithms
