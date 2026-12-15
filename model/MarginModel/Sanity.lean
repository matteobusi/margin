/-
# Margin's protocol: sanity checks

The properties are not vacuous, and each check is needed.

* `Sanity/Setup.lean`: a hash satisfying A2 (`A2_satisfiable`); a semantics satisfying A8
  (`toySem`, `toy_local`); toy kernels that are sound (`P_sound`) and resolve names
  (`P_resolves`).
* `Sanity/Shapes.lean`: four executions: a chain of one, two or three receipts, and a
  final receipt over two dependencies.
* `Sanity/Honest.lean`: an honest execution satisfying every hypothesis of
  `verifier_sound` and `published_true` (`honest_accepted`, `honest_true`); and `no_false`:
  with every check, no accepted leaf states `False`.
* `Sanity/Attacks.lean`: for each check of the image or the verifier that the properties
  need (except `policy`, which `Accepted` restates, and the leaf checks below), an
  execution without it in which a leaf states `False` or an owner never approved.
* `Sanity/Meaning.lean`: for `noShadowing`, `coneClosed`, A6, `allLeaves` and
  `distinct`, a final run without it whose leaves do not mean what the kernels checked.
* `Sanity/Capture.lean`: for `openedClosed`, two executions in which a dependency's
  theorem is read with names it did not mean, and `False` is published; the second also
  passes the check without tags (`WeakClosed`).
-/
import MarginModel.Sanity.Meaning
import MarginModel.Sanity.Capture
