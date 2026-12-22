/-
# Layer 4 refines layer 2, and so layer 1

The whole link between the Rust core and the protocol. `core` is layer 1's `Refinement`
for the guest that runs `guest::check` and the verifier that runs `verifier::verify`, so
layer 1's P1–P8 hold for them: they are `(core …).soundness`, and so on. What layer 1's
words mean (claims, kernels, owner, uses) is what they mean for layer 2's `margin`, with
the parameters `params H W`.

It assumes, besides what layer 1 and layer 2 assume:

* `Correct H W` (`Host.lean`): the host's functions (the parser, the hashes, comparisons)
  compute what they should. The kernels need no assumption here: `params` defines "kernel
  `k` accepts" as what the host's kernel says, and A7 says what that is worth.
* `Says` (`Host.lean`), in `coreGuest` and `CoreAccepts`: the host takes as verified only
  receipts and signatures that are there.
* Aeneas's translation of the Rust code (`Extracted.lean`) is faithful.
-/
module

public import MarginCore.Proofs.Verifier

@[expose] public section

namespace MarginCore

open MarginModel StrandsLean

variable {N E T S D K M : Type} [MarginModel.Formats.DeclForm N E T]

/-- Layer 2's setting, for the core with host `H` and verifier configuration `v`. -/
noncomputable def setting (H : margin_core.host.Host S N T D K M) (W : Ideal N E T D K M)
    (Good : Image → Prop) (KP : Principal → Prop) (Ap : Principal → Msg → Prop)
    (v : margin_core.data.Policy D K) : Setting (syn N E T) where
  P := params H W
  Good := Good
  KP := KP
  Ap := Ap
  V := W.policy v

variable {H : margin_core.host.Host S N T D K M} {W : Ideal N E T D K M} {Good : Image → Prop}
  {KP : Principal → Prop} {Ap : Principal → Msg → Prop} {v : margin_core.data.Policy D K}

/-- **The core refines the protocol**: if the host is correct, and the trust lists that
the verifier relies on are (A6), layer 1's properties hold for the Rust code. -/
noncomputable def core (C : Correct H W)
    (lists : TrustedLists KP Ap Good (params H W).GoodEnv (W.policy v)) :
    Refinement (coreGuest H W Good) Good KP Ap (kernels (params H W)) (VInput D K) :=
  (margin (setting H W Good KP Ap v) lists).restrict (RunInput.read H W) (fun a ↦ W.lists a.lists)
    (CoreAccepts H W v)
    (fun _ _ _ _ h ↦ run_read C h)
    (fun _ _ _ _ _ ⟨_, _, _, leaves, hs, h, hi, hJ, hst⟩ ↦
      ⟨leaves.val.map itemEntry, hst, hi ▸ hJ ▸ verify_holds C hs h⟩)
    (fun _ ↦ rfl)
    (CoreAdmits H W v)
    (fun hG hr ha ↦ admits_accepts C hG hr ha)

/-- **What layer 1's words mean for the core**: a verifier accepts if `verify` passes, and
admits if `admit` does and the environment is correct; the rest is layer 2's
(`margin_fills`), with the parameters `params H W`. -/
theorem core_fills (C : Correct H W)
    (lists : TrustedLists KP Ap Good (params H W).GoodEnv (W.policy v)) :
    (core C lists).Accepts = CoreAccepts H W v ∧
    (core C lists).Admits = CoreAdmits H W v ∧
    (core C lists).claims = claims (params H W) ∧
    (core C lists).base = (fun J ↦ envBase (params H W) J.env) ∧
    (core C lists).kernels = Journal.kernels ∧
    (core C lists).owner = Journal.owner ∧
    (core C lists).uses =
      (fun J ↦ J.uses.map fun u ↦ (u.2.2, fun d ↦ (d.iface, d.module, d.owner) = u)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {B : Bundle Strand}

/-- **What the core gives a reader**: if `verifier::verify` accepts a received receipt,
shown `leaves`, the statements shown are true, read as a reader reads them. (Layer 1's truth,
for the refinement `core`.) -/
theorem core_shown_true (C : Correct H W) (hE : Execution (coreGuest H W Good) Good KP Ap B)
    {h : S} {now : Aeneas.Std.U64} {l : margin_core.data.TrustLists D K} {d : D}
    {j : margin_core.data.Journal D K M} {leaves : Aeneas.Std.Slice (margin_core.data.Item N T)}
    {sigs : Msg} (received : Received B sigs (W.image d) (W.journal j)) (hs : Says H W h sigs)
    (hacc : margin_core.verifier.verify H h v now l d j leaves = .ok (.Ok ())) :
    ShownTrue (setting H W Good KP Ap v) (W.journal j) (leaves.val.map itemEntry) :=
  refinement_shown_true (setting H W Good KP Ap v) (core C) (fun _ ↦ rfl) (fun _ ↦ rfl) hE
    (a := ⟨now, l⟩) received (fun _ ↦ ⟨h, d, j, leaves, hs, hacc, rfl, rfl, rfl⟩)
    fun c _ ↦ verify_holds C hs hacc c

end MarginCore
