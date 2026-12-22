/-
# Layer 3, formats: Margin's bytes

The byte formats of `docs/protocol.md`, as Lean definitions: the specification that
`margin-core`'s encoders and parsers must refine. Read in this order:

* `Formats/Codec.lean`: `Codec`, an encoding that reads back one way (what a parser of
  untrusted bytes needs, and what makes hashing injective); the primitives `u8`, `u32`,
  `uvar`, `str`, `list`, fixed-size bytes; what a parser accepts (`Parses`: exactly the
  encodings of canonical values).
* `Formats/Hash.lean`: what CE must satisfy (`DeclForm`, with its laws, and encodings
  that read back one way: a statement form holds no proof, `header_proof_free`; `refs`
  misses no name, `refs_complete`); every hash, with its domain; interface leaves, trees (RFC 9162
  shape), the environment root; audit paths (RFC 9162 verification), absence proofs, and
  the openings: environment openings give the kernels the environment's declaration or
  its statement form (`envOpening_sound`). **A5 reduced**: each law of `HashLaws`, the
  structure the algorithms' `HashFn` extends (so its Merkle commitment is binding: A5), holds for these formats unless two named
  inputs collide (`CollisionIn`); and a root over a fixed number of leaves determines
  them (`root_inj`), which links the verifier's `allLeaves` to the model's.
* `Formats/Paths.lean`: RFC 9162's verification algorithm climbs the tree `root` builds
  (`climbFrom_eq`, `root_pairUp`), so **an audit path that verifies proves the leaf at its
  index** (`AuditPath.verifies_sound`); **absence proofs are sound** against a strictly
  sorted name tree (`absent_sound`); `env_root` fixes the trees' roots and sizes
  (`envRoot_inj`). Each unless two of the inputs hashed collide.
* `Formats/Journal.lean`: the journal, kernel IDs, owner IDs, the messages an approval
  signs (`approvalMsg_inj`: one message, one purpose and one journal).
* `Formats/Input.lean`: the private input of a run, which the prover makes and the guest
  parses; what an owner gives a citer (`Citation`); what the verifier gets to mark names
  (`EnvNames`).
* `Formats/Vectors.lean`: exact bytes for small values.
* `Formats/Draft/Table.lean`, **not normative**: a term as a table, each distinct subterm
  once. A term has exactly one valid table (`tableEquiv`), and a reader checks that it got
  that one by comparing each node with the one before (`check_iff`).
* `Formats/Draft/CE.lean`, **not normative**: a CE for Lean's names, levels, expressions
  and declarations that satisfies the requirements. The real CE is fixed with
  `margin-core`, in the Aeneas phase.

Not here: trust lists (a JSON profile, signed as bytes; see `docs/trust-lists-v2.md`).
-/
module

public import MarginModel.Concrete.Formats.Vectors
public import MarginModel.Concrete.Formats.Paths
public import MarginModel.Concrete.Formats.Input
public import MarginModel.Concrete.Formats.Draft.CE
