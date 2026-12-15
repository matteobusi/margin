/-
# Margin's protocol: sanity checks

The properties are not vacuous, and each check is needed.

* `Sanity/Setup.lean`: a hash satisfying A2 (`A2_satisfiable`); toy parameters in which
  proving `False` is observable, with sound kernels (`P_sound`) that resolve names
  (`P_resolves`).
* `Sanity/Shapes.lean`: three executions, with one, two or three receipts.
* `Sanity/Honest.lean`: an honest execution satisfying every hypothesis of
  `verifier_sound` and `published_true` (`honest_accepted`, `honest_true`); and `no_false`:
  with every check, no accepted leaf states `False`.
* `Sanity/Attacks.lean`: for each check of the image or the verifier that the properties
  need (except `policy`, which `Accepted` restates, and the leaf checks below), an
  execution without it in which a leaf states `False` or an owner never approved.
* `Sanity/Meaning.lean`: for `noShadowing`, `coneClosed`, `defsInFull`, A6, `allLeaves`
  and `distinct`, a final run without it whose leaves do not mean what the kernels
  checked.
-/
import MarginModel.Sanity.Meaning
