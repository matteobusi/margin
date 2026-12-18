/-
# Margin's protocol: sanity checks

The properties are not vacuous, and each check is needed.

* `Sanity/Setup.lean`: a hash satisfying A2 (`A2_satisfiable`); a semantics satisfying A8
  (`toySem`, `toy_local`); an environment with `sorryAx`, correct for A4
  (`P_envs_correct`); toy kernels that, like nanoda, trust their context and compute on a
  built-in name, and are sound (`P_sound`) and resolve names (`P_resolves`) under the
  kernel contract.
* `Sanity/Shapes.lean`: four executions: a chain of one, two or three receipts, and a
  final receipt over two dependencies.
* `Sanity/Honest.lean`: an honest execution, with a statement-only opening, satisfying
  every hypothesis of `verifier_sound` and `published_true` (`honest_accepted`,
  `honest_true`); and `no_false`:
  with every check and a non-empty policy, no accepted leaf states `False`.
* `Sanity/Attacks.lean`: for each check of the image or the verifier that the properties
  need (except `policy`, which `Accepted` restates, and the leaf checks below), an
  execution without it in which a leaf states `False` or is false, or an owner never
  approved. For the safety parts of `envOpened` and `userKinds`, the rest of the check
  passes (`envSafe_needed`, `userSafe_needed`).
* `Sanity/Meaning.lean`: for `fresh` and `coneClosed`, a final run without
  it whose leaves do not mean what the kernels checked.
* `Sanity/Capture.lean`: two executions in which a dependency's theorem is read with
  names it did not mean, and `False` is published: two dependencies declare `x`
  (`openedClosed`), and a dependency declares its own `Real.pi` (`fresh` in its run).
* `Sanity/Granularity.lean`: `fresh` checked over keys only, and `openedClosed` checked
  for one source of a diamond: each passes, and `False` is published.
* `Sanity/Verify.lean`: the verifier algorithm (layer 2), run on the honest receipt
  (accepts) and on two bad ones (it names the failing check).
* `Sanity/Run.lean`: the guest algorithm (layer 2), with the toy kernels as a program:
  it computes the interface and commits the honest journal; on two bad inputs it names
  the failing check.
* `Sanity/Owners.lean`: two honest runs of two owners, every check passing: owner `3`'s
  module declares a block (one declaration, two names), owner `1` cites it with `3`'s
  approval, and lists it in `uses`.
-/
module

public import MarginModel.Sanity.Meaning
public import MarginModel.Sanity.Owners
public import MarginModel.Sanity.Verify
public import MarginModel.Sanity.Run
public import MarginModel.Sanity.Granularity
