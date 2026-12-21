/-
# Layer 3, links: layer 2 read off the bytes

Layer 2 (`Spec.lean`) is abstract in its trees, declarations and environments. Here
are component lemmas toward reading each off the formats. They are not yet
composed into "the byte checks imply layer 2's" (README, "What is not modelled"):

* `Link/Tree.lean`: the bytes' RFC 9162 root is the tree `Tree.ofList` of the algorithms'
  Merkle commitment folded with SHA-256 (`root_ofList_link`); their root is the
  same tree folded with its hashes.
* `Link/Decl.lean`: a layer-2 declaration read from a CE declaration has `entry(d)` for its
  entry, `header(d)` for its statement-only entry, `names(d)` for its names and mentions
  only `refs(d)`.
* `Link/Env.lean`: layer 2's `envDecl` read off an environment's bytes; an environment
  opening that verifies gives a declaration of the environment with its axioms and names
  (`envOpening_link`, `envDecl_link`, what layer 2's `envOpened` asks), and an absence
  proof shows `envDecl = none` (`fresh_link`, what layer 2's `fresh` asks); each unless
  two named inputs collide.
-/
module

public import MarginModel.Concrete.Link.Tree
public import MarginModel.Concrete.Link.Decl
public import MarginModel.Concrete.Link.Env
