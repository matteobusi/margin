/-
# Links: layer 1 read off the bytes

Layer 1 (`Protocol.lean`) is abstract in its trees, declarations and environments. Here
each is shown to be what the formats (layer 3) compute, so that a layer-1 check is the
check on the bytes:

* `Link/Tree.lean`: layer 1's interface root is RFC 9162's root over the leaf digests
  (`root_ofList_link`).
* `Link/Decl.lean`: a layer-1 declaration read from a CE declaration has `entry(d)` for its
  entry, `header(d)` for its statement-only entry, `names(d)` for its names and mentions
  only `refs(d)`.
* `Link/Env.lean`: layer 1's `envDecl` read off an environment's bytes; an environment
  opening that verifies gives a declaration of the environment with its axioms and names
  (`envOpening_link`, `envDecl_link`, layer 1's `envOpened`), and an absence proof shows
  `envDecl = none` (`fresh_link`, layer 1's `fresh`).
-/
import MarginModel.Link.Tree
import MarginModel.Link.Decl
import MarginModel.Link.Env
