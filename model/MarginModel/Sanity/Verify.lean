/-
# Sanity checks: the verifier algorithm runs

`Algorithms.verify` on the honest receipt of `Sanity/Honest.lean` accepts; on the same
receipt with a revoked image, or without the signature, it names the failing check.
-/
import MarginModel.Sanity.Honest
import MarginModel.Algorithms.Verifier

namespace MarginModel.Sanity

open MarginModel Algorithms

example : verify P V0 0 L0 [.sig 2 (.lists L0)] 7 JH (shown1 thm1) = none := by
  decide +kernel

example : verify P V0 0 L0 [] 7 JH (shown1 thm1) = some .signed := by
  decide +kernel

example : verify P V0 0 { L0 with checkers := L0.checkers.map ({ · with status := .revoked }) }
    [.sig 2 (.lists { L0 with checkers := L0.checkers.map ({ · with status := .revoked }) })]
    7 JH (shown1 thm1) = some .imageListed := by
  decide +kernel

end MarginModel.Sanity
