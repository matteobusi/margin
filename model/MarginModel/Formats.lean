/-
# Margin's formats

The byte formats of `docs/protocol.md`, as Lean definitions: the specification that
`margin-core`'s encoders and parsers must refine. Read in this order:

* `Formats/Codec.lean`: `Codec`, an encoding that reads back one way (what a parser of
  untrusted bytes needs, and what makes hashing injective); the primitives `u8`, `u32`,
  `uvar`, `str`, `list`, fixed-size bytes.
* `Formats/Hash.lean`: what CE must satisfy (`DeclForm`, with its laws, and encodings
  that read back one way); every hash, with its domain; interface leaves, trees (RFC 9162
  shape), the environment root; audit paths (RFC 9162 verification), absence proofs, and
  the openings that travel between owners. **A2 reduced**: each field of the model's
  `HashFn` (`leaf_inj`, `node_inj`, `leaf_ne_node`, `empty_ne_node`, `empty_ne_leaf`)
  holds for these formats unless SHA-256 has a collision; and a root over a fixed number
  of leaves determines them (`root_inj`), which links the verifier's `allLeaves` to the
  model's.
* `Formats/Journal.lean`: the journal, kernel IDs, owner IDs, the messages an approval
  signs (`approvalMsg_inj`: one message, one purpose and one journal).
* `Formats/Vectors.lean`: exact bytes for small values.
* `Formats/Draft/CE.lean`, **not normative**: a CE for Lean's names, levels, expressions
  and declarations that satisfies the requirements. The real CE is fixed with
  `margin-core`, in the Aeneas phase.

Not here: the rest of the guest's private input (user declarations, kernel choices,
approvals), which only the prover makes; trust lists (a JSON profile, signed as bytes;
see `docs/trust-lists-v2.md`).
-/
import MarginModel.Formats.Vectors
import MarginModel.Formats.Draft.CE
