/-
# Algorithms: the verifier

Layer 2 of the model. `Protocol.lean` (layer 1) says what an accepted receipt satisfies
(`VAccepts`: every `VCheck` holds). Here is how a verifier decides it: the steps it runs,
on what it actually receives, as a function that can be run.

What it receives:
* its configuration `V` (`Policy`), and the current time `now`;
* the trust lists `L`, and the signature file: a list of signatures (`sigs`);
* the receipt of image `i` with journal `J`;
* the published leaves `shown`.

`verify` runs the checks in the order of `docs/protocol.md`, "Verification", and returns
the first that fails, or `none`. It checks more than layer 1 needs, as the spec does: that
the lists have not expired, that the image entry's axioms are the version's `Ax`, and that
the leaves are as many as the journal says, in strictly increasing name order (in the
formats: name hash).

Results:
* `verify_sound`: if `verify` returns `none`, the verifier of layer 1 accepts (the
  signature file, as one message, `sigsMsg sigs`);
* `verify_accepted`: so every property of `Properties.verifier_sound` holds for it.
-/
module

public import MarginModel.Properties

@[expose] public section

namespace MarginModel.Algorithms

open MarginModel StrandsLean

variable {σ : Syntax}

/-- The signature file, as the one message layer 1's verifier receives. -/
def sigsMsg : List Msg → Msg
  | [] => .τ
  | m :: ms => .pair m (sigsMsg ms)

/-- The trusted signers with a signature on `L` in the file, each once. -/
def validSigners (V : Policy) (L : TrustLists) (sigs : List Msg) : List ℕ :=
  (V.signers.filter fun s ↦ Msg.sig s (.lists L) ∈ sigs).dedup

/-- One step: whether check `c` passes. -/
def vcheck (P : Params σ) (V : Policy) (now : ℕ) (L : TrustLists) (sigs : List Msg) (i : ℕ)
    (J : Journal) (shown : List (Entry σ)) : VCheck → Bool
  -- The configuration is usable; the lists name each image and environment once.
  | .configOK => V.signers ≠ [] ∧ 0 < V.threshold ∧ V.require ≠ [] ∧ V.require.all (· ≠ []) ∧
      V.envRequire ≠ [] ∧ V.envRequire.all (· ≠ [])
  | .listsOK => (L.checkers.map (·.image)).Nodup ∧ (L.envs.map (·.root)).Nodup
  -- The lists: signed by `threshold` trusted signers, recent enough, not expired.
  | .signed => V.threshold ≤ (validSigners V L sigs).length
  | .recent => V.minSeq ≤ L.sequence ∧ now < L.notAfter
  -- The image: listed and not revoked; the journal is its own and public.
  | .imageListed => L.checkers.any fun c ↦ c.image = i ∧ c.status ≠ .revoked
  | .isPublic => J.isPublic
  | .selfId => J.self = i
  -- The kernels: each listed for the image; the policy's clauses each met.
  | .kernelsListed => J.kernels.all fun k ↦
      L.checkers.any fun c ↦ c.image = i ∧ c.status ≠ .revoked ∧ k ∈ c.kernels
  | .policy => V.require.all fun c ↦ c.any (· ∈ J.kernels)
  -- The environment: listed and not revoked. Image and environment of the verifier's
  -- version; the image built with the version's axioms.
  | .envListed => L.envs.any fun e ↦ e.root = J.env ∧ e.status ≠ .revoked ∧
      V.envRequire.all fun c ↦ c.any (· ∈ e.checkedBy)
  | .formats => (L.checkers.all fun c ↦ c.image = i → c.format = V.format ∧ c.axioms = P.Ax) ∧
      L.envs.all fun e ↦ e.root = J.env → e.format = V.format
  -- The leaves: as many as the journal says, in strictly increasing name order; their
  -- tree's root is the journal's.
  | .allLeaves => shown.length = J.size ∧ shown.Pairwise (·.name < ·.name) ∧
      P.H.root (Tree.ofList (shown.map .pub)) = J.iface

/-- The checks, in order. -/
def vchecks : List VCheck :=
  [.configOK, .listsOK, .signed, .recent, .imageListed, .isPublic, .selfId, .kernelsListed, .policy, .envListed,
    .formats, .allLeaves]

/-- **The verifier**: the first check that fails, or `none` (accept). -/
def verify (P : Params σ) (V : Policy) (now : ℕ) (L : TrustLists) (sigs : List Msg) (i : ℕ)
    (J : Journal) (shown : List (Entry σ)) : Option VCheck :=
  vchecks.find? fun c ↦ !vcheck P V now L sigs i J shown c

/-! ## Refinement -/

theorem mem_vchecks (c : VCheck) : c ∈ vchecks := by cases c <;> decide

theorem subterm_sigsMsg {m : Msg} : ∀ {sigs : List Msg}, m ∈ sigs → m ⊏ sigsMsg sigs
  | _ :: _, .head _ => Or.inr (Or.inl (by cases m <;> simp [Subterm]))
  | _ :: _, .tail _ h => Or.inr (Or.inr (subterm_sigsMsg h))

/-- Each step decides its check of layer 1. -/
theorem vcheck_sound {P : Params σ} {V now L sigs i J shown} {c : VCheck}
    (h : vcheck P V now L sigs i J shown c = true) : c.holds P V L (sigsMsg sigs) i J shown := by
  cases c <;> simp_all [vcheck, VCheck.holds]
  case signed =>
    refine ⟨validSigners V L sigs, List.nodup_dedup _, h, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · exact (List.mem_filter.1 (List.mem_dedup.1 hs)).1
    · exact subterm_sigsMsg (by simpa using (List.mem_filter.1 (List.mem_dedup.1 hs)).2)
  case formats =>
    exact ⟨fun c hc hi ↦ ((h.1 c hc).resolve_left (not_not.2 hi)).1,
      fun e he hr ↦ (h.2 e he).resolve_left (not_not.2 hr)⟩

/-- **Refinement**: if `verify` accepts, layer 1's verifier accepts. -/
theorem verify_sound {P : Params σ} {V now L sigs i J shown}
    (h : verify P V now L sigs i J shown = none) : VAccepts P V L (sigsMsg sigs) i J shown :=
  fun c ↦ vcheck_sound (by simpa using List.find?_eq_none.1 h c (mem_vchecks c))

/-- **The properties hold for the algorithm**: a receipt and signature file that `verify`
accepts give everything `Properties.verifier_sound` gives. -/
theorem verify_accepted {P : Params σ} {Good GoodEnv KP : ℕ → Prop} {Ap : ℕ → Msg → Prop}
    {B : Bundle Strand} (hE : Execution (guest P Good) KP Ap B) (V : Policy)
    (lists : TrustedLists KP Ap Good GoodEnv V) (now : ℕ) (L : TrustLists) (sigs : List Msg)
    (i : ℕ) (J : Journal) (shown : List (Entry σ)) (received : Received B (sigsMsg sigs) i J)
    (h : verify P V now L sigs i J shown = none) :
    Accepted P Good GoodEnv KP Ap V i J shown :=
  Properties.verifier_sound hE V lists L (sigsMsg sigs) i J shown received (verify_sound h)

end MarginModel.Algorithms
