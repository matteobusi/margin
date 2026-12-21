/-
# The contract: Margin's protocol, and what a layer must give

**This file, and the goal at the top of `Properties.lean`, say what the model proves.**
What they mean for Margin is on one page of layer 2 (`margin_fills`, in
`Spec/Refinement.lean`). The rest are definitions those use, or proofs, which Lean checks.

**How the protocol is modelled.** As a strand space, with the StrandsLean library. Each
participant's run is a *strand*: the list of messages it sends (`⊕`) and receives (`⊖`),
in order. The protocol is its *strand space* (`Space`): the strands of the honest roles
(`Honest`) and of the attacker (`Pen`), each a step it can take. An *execution* is a
bundle of the space (StrandsLean's `StrandspaceBundle`): a finite set of its strands in
which every message received was sent before. So the executions contain every attack
the attacker can make.

**The participants.**

* An *owner* approves a journal by signing it.
* A *prover* runs an image (a program) on a witness (receipts and signatures) and a
  private input (its proofs), and publishes a *receipt* `zk i j`: "image `i` ran, and
  its output is journal `j`". It never sends its private input.
* Margin signs *trust lists* with its list key.
* A *verifier* receives signatures and a receipt, and accepts it or not.
* An owner *opens* one sealed part of a run to someone, by sending the part's key.
* The *attacker* controls the network, has the keys of the compromised principals, runs
  any image, good ones included, on any private input, makes images of its own, and may
  steal the seeds of runs.

**Kernels.** A kernel accepts or not a proof of a statement, in a context of statements
it takes as given. A statement is *checked* by a kernel, from a base, if a finite tree
of its acceptances leads down to statements of the base (`Checked`).

**The assumptions.** A1 (zero-knowledge proofs): a receipt shows only its journal
(`Subterm`), and only a run makes a receipt of a good image (`Pen.prove`). A2
(signatures): only the holder of a key signs with it (`Pen.key`, `Pen.sign`). A3
(hiding): someone without the keys of parts `ks` of a run with seed `m` learns only
`blind m ks j` of a journal `j` (a layer's `Refinement`), also with the keys of other
parts and what was opened with them; and a key shows neither the seed nor another key.
Only P7 uses A3, as a hypothesis (`Refinement.KeysHide`): a symbolic model can only
assume it. A4 (a correct guest): the *good* images run the guest; every other image is
the attacker's (`Pen.forge`). Layer 2 adds A5–A8 (hashes, trust lists, kernels, Lean).

**What a layer gives** (`Refinement`): what journals, trust lists, private inputs and
kernels are; what a receipt claims; who owns a journal and whose modules it uses; what
the verifier accepts, and which receipts it admits; which inputs give outsiders the same
view, or the same up to parts sealed under some keys, and what a journal shows to
someone without those keys. And seven facts, each about one role alone, with no attacker (`Refinement`).

**The goal** (`Properties.lean`), for every layer and every execution: P1 soundness
(with exactly the claims shown), P2 truth, P3 approval, P4 attribution, P5
completeness, P6 zero knowledge, P7 hiding, P8 composition; and a more concrete layer
keeps them all.
-/
module

public import StrandsLean.Common.EmbeddedTraceStrands
public import StrandsLean.Common.Bundles

@[expose] public section

namespace MarginModel.Abstract

open StrandsLean

variable {J L : Type}

/-! ## Identifiers

Each kind of identifier has its own type, so that the model cannot use one for another. -/

/-- A principal: the holder of a signing key (an owner, or Margin's list key). -/
structure Principal where
  id : ℕ
  deriving DecidableEq, Repr

/-- An image ID: the program that a receipt says was run. -/
structure Image where
  id : ℕ
  deriving DecidableEq, Repr

/-! ## Messages -/

/-- Messages, over journals `J` and trust lists `L`. -/
inductive Msg (J L : Type) where
  /-- The empty message (StrandsLean needs one; never sent). -/
  | τ : Msg J L
  /-- Public data (in the model, only the tags of approvals). -/
  | data : ℕ → Msg J L
  /-- A journal. -/
  | jr : J → Msg J L
  /-- Trust lists. -/
  | lists : L → Msg J L
  /-- The seed of a run: a fresh random value, which its owner keeps. -/
  | seed : ℕ → Msg J L
  /-- `sealKey m k`: the key that seals part `k` of the run with seed `m`. Anyone with `m`
  can compute it. That it shows neither `m` nor the keys of other parts is part of A3. -/
  | sealKey : ℕ → ℕ → Msg J L
  /-- The signing key of a principal. -/
  | priv : Principal → Msg J L
  /-- The signature of a principal on a message. It does not hide the message. -/
  | sig : Principal → Msg J L → Msg J L
  /-- A pair of messages. -/
  | pair : Msg J L → Msg J L → Msg J L
  /-- A receipt: image `i` ran on some witness and committed journal `j`. -/
  | zk : Image → Msg J L → Msg J L
  deriving DecidableEq

/-- `Subterm a b`: message `a` can be seen inside message `b`.

**Assumption A1 (zero knowledge).** Inside `zk i j`, only `j` can be seen: a receipt
does not show its witness. -/
def Subterm (a : Msg J L) : Msg J L → Prop
  | .sig k m => a = .sig k m ∨ Subterm a m
  | .pair g h => a = .pair g h ∨ Subterm a g ∨ Subterm a h
  | .zk i j => a = .zk i j ∨ Subterm a j
  | b => a = b

/-- (Lean plumbing: StrandsLean needs `Subterm` to be decidable.) -/
instance instDecidableSubterm [DecidableEq J] [DecidableEq L] (a : Msg J L) :
    (b : Msg J L) → Decidable (Subterm a b)
  | .τ | .data _ | .jr _ | .lists _ | .seed _ | .sealKey _ _ | .priv _ =>
    inferInstanceAs (Decidable (a = _))
  | .sig _ m =>
    have := instDecidableSubterm a m
    inferInstanceAs (Decidable (_ ∨ _))
  | .pair g h =>
    have := instDecidableSubterm a g
    have := instDecidableSubterm a h
    inferInstanceAs (Decidable (_ ∨ _ ∨ _))
  | .zk _ j =>
    have := instDecidableSubterm a j
    inferInstanceAs (Decidable (_ ∨ _))

variable [DecidableEq J] [DecidableEq L]

/-- Messages are StrandsLean terms; `a ⊏ b` is `Subterm a b`. -/
instance : TermSig (Msg J L) where
  subterm := Subterm
  τ := .τ

/-- A strand: an identifier and a list of sent (`⊕`) and received (`⊖`) messages. -/
abbrev Strand (J L : Type) : Type := EmbeddedTraceStrand (Msg J L)

/-- Plain data: what journals and trust lists are made of. No key, signature, seed or
receipt is plain. -/
def Plain : Msg J L → Prop
  | .data _ | .jr _ | .lists _ => True
  | .pair g h => Plain g ∧ Plain h
  | _ => False

/-- The two purposes of an owner's approval: publishing a final journal, and letting
another owner build on a module journal. A signature for one purpose is never a
signature for the other. -/
inductive Purpose where
  | publish | cite
  deriving DecidableEq

/-- What an owner signs to approve journal `j` for purpose `p`: a tag for the purpose,
with the journal. -/
def approval (p : Purpose) (j : J) : Msg J L :=
  .pair (.data (match p with | .publish => 0 | .cite => 1)) (.jr j)

/-! ## Kernels -/

/-- **Kernels**, abstractly. A kernel (`Id`) accepts or not a proof (`Proof`) of a
statement (`Stmt`), in a context: statements it takes as given. Statements are closed:
each carries what its names mean, so it means the same wherever it is read. -/
structure Kernels where
  Id : Type
  Stmt : Type
  Proof : Type
  Accepts : Id → List Stmt → Stmt → Proof → Prop

/-- **Statement `s` is checked by kernel `k`, from `Base`**: `s` is in `Base`, or `k`
accepts a proof of `s` in a context of checked statements. So a finite tree of
acceptances by `k`, down to statements of `Base`. -/
inductive Checked (K : Kernels) (k : K.Id) (Base : K.Stmt → Prop) : K.Stmt → Prop
  | base (s : K.Stmt) : Base s → Checked K k Base s
  | step (ctx : List K.Stmt) (s : K.Stmt) (p : K.Proof) : K.Accepts k ctx s p →
      (∀ c ∈ ctx, Checked K k Base c) → Checked K k Base s

/-- **Kernel `k` is sound**, for a notion of truth `Holds`: it accepts a proof of a
statement only if the statement holds whenever its context does. -/
def Kernels.Sound (K : Kernels) (Holds : K.Stmt → Prop) (k : K.Id) : Prop :=
  ∀ ctx s p, K.Accepts k ctx s p → (∀ c ∈ ctx, Holds c) → Holds s

/-! ## Guests and good images

A *guest* says what images do: `Run i w x j` means "image `i`, run on witness `w` and
private input `x`, can commit `j`". The witness is messages: the receipts and signatures
the run uses. The private input (of type `I`) is what the prover never sends: its proofs
above all. `deps x`: the journals of the dependency receipts a run on `x` uses. A journal
is always plain data. The *good* images (`Good`) are those that run
the guest (assumption A4). Every other image is the attacker's, whatever the guest says
(`Pen.forge`). -/

structure Guest (J L I : Type) where
  Run : Image → Msg J L → I → Msg J L → Prop
  deps : I → List J
  run_plain : ∀ {i w x j}, Run i w x j → Plain j

variable {I : Type}

/-! ## Roles -/

/-- The attacker's steps. `KP a`: the key of principal `a` is compromised.

**Assumption A2 (signatures).** The only way to make `sig a m` is `sign`, which needs
`priv a`; only `key` sends `priv a`, and only if `a` is compromised. -/
inductive Pen (G : Guest J L I) (Good : Image → Prop) (KP : Principal → Prop) : Strand J L → Prop
  /-- Say any data, journal or trust list. -/
  | data (d i : ℕ) : Pen G Good KP (i, [⊕ .data d])
  | jr (j : J) (i : ℕ) : Pen G Good KP (i, [⊕ .jr j])
  | lists (l : L) (i : ℕ) : Pen G Good KP (i, [⊕ .lists l])
  /-- Drop, copy, pair and split messages. -/
  | flush (g : Msg J L) (i : ℕ) : Pen G Good KP (i, [⊖ g])
  | tee (g : Msg J L) (i : ℕ) : Pen G Good KP (i, [⊖ g, ⊕ g, ⊕ g])
  | cat (g h : Msg J L) (i : ℕ) : Pen G Good KP (i, [⊖ g, ⊖ h, ⊕ .pair g h])
  | sep (g h : Msg J L) (i : ℕ) : Pen G Good KP (i, [⊖ .pair g h, ⊕ g, ⊕ h])
  /-- Use the key of a compromised principal; sign with any key it has. -/
  | key (a : Principal) (i : ℕ) : KP a → Pen G Good KP (i, [⊕ .priv a])
  | sign (a : Principal) (m : Msg J L) (i : ℕ) : Pen G Good KP (i, [⊖ .priv a, ⊖ m, ⊕ .sig a m])
  /-- Steal the seed of a run. Only this step sends a seed. -/
  | steal (m i : ℕ) : Pen G Good KP (i, [⊕ .seed m])
  /-- Compute the key of any part of a run from its seed. -/
  | derive (m k i : ℕ) : Pen G Good KP (i, [⊖ .seed m, ⊕ .sealKey m k])
  /-- Read the message of a signature, the journal of a receipt. -/
  | unsign (a : Principal) (m : Msg J L) (i : ℕ) : Pen G Good KP (i, [⊖ .sig a m, ⊕ m])
  | journal (img : Image) (j : Msg J L) (i : ℕ) : Pen G Good KP (i, [⊖ .zk img j, ⊕ j])
  /-- Run any image on a witness it has and any private input (any proofs it knows), and
  make the receipt (A1: the only way to make a receipt of a good image). -/
  | prove (img : Image) (w : Msg J L) (x : I) (j : Msg J L) (i : ℕ) : G.Run img w x j →
      Pen G Good KP (i, [⊖ w, ⊕ .zk img j])
  /-- Make a receipt of an image of its own (one that is not good) for any plain journal. -/
  | forge (img : Image) (w j : Msg J L) (i : ℕ) : ¬ Good img → Plain j →
      Pen G Good KP (i, [⊖ w, ⊕ .zk img j])

/-- The honest roles. `Ap a m`: principal `a` decides to sign `m` (an owner approves a
journal; Margin's list key signs trust lists).

* `approve`: a signer signs only what it decides to.
* `prover`: runs an image on private input `inp` and witness `pair r x`. `r` (the
  receipts and approvals of the dependencies) comes from the network; `x` (approvals
  given to it directly) stays private, and holds only genuine approvals and no receipt.
  It sends only the receipt.
* `verifier`: receives signatures (on trust lists) and a receipt. What it accepts is a
  layer's `Accepts`.
* `opening`: an owner sends the key of part `k` of its run with seed `m`, to anyone,
  compromised principals included. (The part itself, and the proof that it is in the
  run's journal, are plain data, which the attacker may have anyway.) -/
inductive Honest (G : Guest J L I) (Ap : Principal → Msg J L → Prop) : Strand J L → Prop
  | approve (a : Principal) (m : Msg J L) (i : ℕ) :
      Ap a m → Honest G Ap (i, [⊖ m, ⊕ .sig a m])
  | prover (img : Image) (r x : Msg J L) (inp : I) (j : Msg J L) (i : ℕ) :
      G.Run img (.pair r x) inp j →
      (∀ a m, Msg.sig a m ⊏ x → Ap a m) →
      (∀ i' d, ¬ Msg.zk i' d ⊏ x) →
      Honest G Ap (i, [⊖ r, ⊕ .zk img j])
  | verifier (sigs : Msg J L) (img : Image) (j : Msg J L) (i : ℕ) :
      Honest G Ap (i, [⊖ sigs, ⊖ .zk img j])
  | opening (m k : ℕ) (i : ℕ) :
      Honest G Ap (i, [⊕ .sealKey m k])

/-! ## The strand space and its executions -/

/-- **The protocol's strand space**: its strands are the attacker's and the honest
roles'. -/
def Space (G : Guest J L I) (Good : Image → Prop) (KP : Principal → Prop)
    (Ap : Principal → Msg J L → Prop) (s : Strand J L) : Prop :=
  Pen G Good KP s ∨ Honest G Ap s

/-- **An execution**: a bundle of the strand space (StrandsLean's `StrandspaceBundle`: a
finite graph of strand nodes, in which every node that receives a message is linked to
exactly one node that sent it before, `IsBundle`; and whose strands are all in the
space, `BundleInSS`). -/
abbrev Execution (G : Guest J L I) (Good : Image → Prop) (KP : Principal → Prop)
    (Ap : Principal → Msg J L → Prop) (B : Bundle (Strand J L)) : Prop :=
  StrandspaceBundle B (Space G Good KP Ap)

/-- In execution `B`, a verifier received signatures `sigs` and the receipt
`zk i (jr j)`. -/
def Received (B : Bundle (Strand J L)) (sigs : Msg J L) (i : Image) (j : J) : Prop :=
  ∃ n0, (⟨(n0, [⊖ sigs, ⊖ .zk i (.jr j)]), 1⟩ : Node (Strand J L)) ∈ B

/-- The signatures in `m` are authentic: each by an uncompromised principal was approved
by that principal. -/
def Authentic (KP : Principal → Prop) (Ap : Principal → Msg J L → Prop) (m : Msg J L) : Prop :=
  ∀ a x, Msg.sig a x ⊏ m → ¬ KP a → Ap a x

/-- **Journal `j` is valid for image `i`**: a run of `i` commits it, on a witness whose
signatures are authentic and whose receipts, of any image, are valid too (so a finite
tree of runs made it); or `i` is not good, and `j` is plain (the attacker made it). A
good image must itself refuse the receipts of images that are not good. -/
inductive Valid (G : Guest J L I) (Good : Image → Prop) (KP : Principal → Prop)
    (Ap : Principal → Msg J L → Prop) : Image → Msg J L → Prop
  | mk (i : Image) (w : Msg J L) (x : I) (j : Msg J L) : G.Run i w x j → Authentic KP Ap w →
      (∀ i' d, Msg.zk i' d ⊏ w → Valid G Good KP Ap i' d) → Valid G Good KP Ap i j
  | forged (i : Image) (j : Msg J L) : ¬ Good i → Plain j → Valid G Good KP Ap i j

/-- The owners a journal names: its own, and those of the modules it says it uses. -/
def owners (owner : J → Principal) (uses : J → List (Principal × (J → Prop))) (j : J) :
    List Principal :=
  owner j :: (uses j).map (·.1)

/-- **Journal `j` is approved**, with owners read by `owner` and the modules of others
it says it uses by `uses` (each an owner, and which of its journals): its owner approved
publishing it, and each owner it says it uses approved citing a journal of its own that
`j` names. Compromised owners approve anything. -/
def Approved (KP : Principal → Prop) (Ap : Principal → Msg J L → Prop) (owner : J → Principal)
    (uses : J → List (Principal × (J → Prop))) (j : J) : Prop :=
  (¬ KP (owner j) → Ap (owner j) (approval .publish j)) ∧
  ∀ u ∈ uses j, ¬ KP u.1 → ∃ d, u.2 d ∧ owner d = u.1 ∧ Ap u.1 (approval .cite d)

/-- **Journal `d` is in the tree of journal `j`**, for image `i`: a run of `i` that
commits `j` used `d` as a dependency, or used one in whose tree `d` is. -/
inductive InTree (G : Guest J L I) (i : Image) : J → J → Prop
  | dep {w x j d} : G.Run i w x (.jr j) → d ∈ G.deps x → InTree G i j d
  | step {j e d} : InTree G i j e → InTree G i e d → InTree G i j d

/-! ## Refinements

A lower layer fills in the protocol: what journals, trust lists and private inputs are
(`J`, `L`, `I`), the guest, and the rest below. It then proves seven facts, each about
one role alone, with no attacker. `Properties.lean` proves the goal from them, for every
execution. -/

/-- **A refinement**: what a layer fixes, and what it proves. Given the guest `G`, the
good images `Good`, the compromised principals `KP` and what honest signers sign `Ap`,
the layer fixes:

* the kernels `K`;
* what receipts say: a receipt of image `i` with journal `j` claims statements
  `claims i j`, from base `base j` (the statements it takes as given: its environment),
  checked by kernels `kernels j`;
* what a verifier accepts: `Accepts a shown sigs i j`, on its own inputs `a`, the
  statements it is shown `shown`, the signatures `sigs` and the receipt `zk i (jr j)`;
* who owns a journal (`owner`), and the modules of other owners it says it uses
  (`uses`);
* `SameView x x'`: private inputs `x` and `x'` agree on all that a receipt is meant to
  show. What it leaves out is what zero knowledge protects: proofs above all;
* `Sealed m ks x x'`: private inputs `x` and `x'` agree on the same things, but for parts
  sealed under the keys `sealKey m k` with `k` in `ks` (for example, statements a run
  keeps private); `blind m ks j`: what someone without those keys can learn from journal
  `j` (A3);
* `Admits a sigs i j`: the verifier's inputs and signatures trust image `i` and what
  journal `j` says of itself (its base, its kernels, that it is meant for verifiers).
  It does not look at the statements.

It proves:

* `accepts_claims`: on authentic signatures, a verifier accepts only a receipt of a good image
  that lists a kernel, shown exactly the statements it claims;
* `accepts_approved`: on authentic signatures, a verifier accepts only a valid journal that is
  approved (`Approved`);
* `run_names_deps`: the owners of a run's journal and of the modules it says it uses
  (`owners`) include those of each of its dependencies;
* `admits_accepted`: a verifier that admits a receipt of a run of a good image accepts it,
  shown every statement it claims;
* `claims_checked`: a valid receipt of a good image claims only statements that each kernel it
  lists checked, from its base;
* `proof_free`: two runs of a good image, with private inputs of the same view, commit
  the same journal;
* `sealed_blind`: two runs of a good image, with private inputs that agree but for parts
  sealed under some keys, commit journals with the same `blind` for those keys. -/
structure Refinement (G : Guest J L I) (Good : Image → Prop) (KP : Principal → Prop)
    (Ap : Principal → Msg J L → Prop) (K : Kernels) (A : Type) where
  claims : Image → J → List K.Stmt
  base : J → K.Stmt → Prop
  kernels : J → List K.Id
  Accepts : A → List K.Stmt → Msg J L → Image → J → Prop
  owner : J → Principal
  uses : J → List (Principal × (J → Prop))
  Admits : A → Msg J L → Image → J → Prop
  SameView : I → I → Prop
  Sealed : ℕ → List ℕ → I → I → Prop
  blind : ℕ → List ℕ → J → J
  accepts_claims : ∀ {a shown sigs i j}, Authentic KP Ap sigs → Accepts a shown sigs i j →
    Good i ∧ kernels j ≠ [] ∧ shown = claims i j
  accepts_approved : ∀ {a shown sigs i j}, Authentic KP Ap sigs → Accepts a shown sigs i j →
    Valid G Good KP Ap i (.jr j) → Approved KP Ap owner uses j
  run_names_deps : ∀ {i w x j}, Good i → G.Run i w x (.jr j) →
    ∀ d ∈ G.deps x, owners owner uses d ⊆ owners owner uses j
  admits_accepted : ∀ {a sigs i w x j}, Good i → G.Run i w x (.jr j) → Admits a sigs i j →
    Accepts a (claims i j) sigs i j
  claims_checked : ∀ {i j}, Good i → Valid G Good KP Ap i (.jr j) →
    ∀ s ∈ claims i j, ∀ k ∈ kernels j, Checked K k (base j) s
  proof_free : ∀ {i w w' x x' j j'}, Good i → G.Run i w x j → G.Run i w' x' j' →
    SameView x x' → j = j'
  sealed_blind : ∀ {m ks i w w' x x' j j'}, Good i → G.Run i w x (.jr j) → G.Run i w' x' (.jr j') →
    Sealed m ks x x' → blind m ks j = blind m ks j'

/-- Message `t` is seen in execution `B`: it can be seen inside a message sent or
received. -/
def Seen (B : Bundle (Strand J L)) (t : Msg J L) : Prop :=
  ∃ n ∈ B, t ⊏ Node.unsTerm n

/-- **Assumption A3 (hiding)**, in execution `B`, for a relation `LooksSame` on journals
("nobody in `B` can tell them apart"): two journals look the same if they are equal
without some keys (`blind`), and nobody in `B` sees those keys or the seed they come from. The model cannot say what someone
deduces from a journal, so `LooksSame` is any relation of which this is true. A `blind`
that forgets too much makes it plainly false. -/
def Refinement.KeysHide {G : Guest J L I} {Good : Image → Prop} {KP : Principal → Prop}
    {Ap : Principal → Msg J L → Prop} {K : Kernels} {A : Type} (R : Refinement G Good KP Ap K A)
    (B : Bundle (Strand J L)) (LooksSame : J → J → Prop) : Prop :=
  ∀ m ks j j', ¬ Seen B (.seed m) → (∀ k ∈ ks, ¬ Seen B (.sealKey m k)) → R.blind m ks j = R.blind m ks j' →
    LooksSame j j'

end MarginModel.Abstract
