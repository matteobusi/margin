/- Run `lake env lean Axioms.lean`: the axioms each property depends on. -/
import MarginModel
open MarginModel
#print axioms Properties.keys_secret
#print axioms Properties.signatures_authentic
#print axioms Properties.receipts_valid
#print axioms Properties.receipt_tree_ok
#print axioms Properties.final_owner_approved
#print axioms Properties.proofs_not_transmitted
#print axioms Properties.public_entries_proof_free
#print axioms Properties.openings_sound
#print axioms Properties.verifier_sound
#print axioms Sanity.A2_satisfiable
#print axioms Sanity.honest_execution
#print axioms Sanity.shadowing_refused
#print axioms Sanity.hidden_definition_refused
#print axioms Sanity.missing_definition_refused
