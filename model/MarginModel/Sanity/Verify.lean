/-
# Sanity checks: the verifier algorithm runs

`Algorithms.verify` on the honest receipt of `Sanity/Honest.lean` accepts; on the same
receipt with a revoked image, without the signature, with expired lists, with a
threshold of `0`, or with an image listed twice, it names the failing check.
-/
module

public import MarginModel.Sanity.Honest
public import MarginModel.Algorithms.Verifier

@[expose] public section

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

example : verify P V0 1 L0 [.sig 2 (.lists L0)] 7 JH (shown1 thm1) = some .recent := by
  decide +kernel

example : verify P { V0 with threshold := 0 } 0 L0 [] 7 JH (shown1 thm1) = some .configOK := by
  decide +kernel

example : verify P V0 0 { L0 with checkers := L0.checkers ++ L0.checkers }
    [.sig 2 (.lists { L0 with checkers := L0.checkers ++ L0.checkers })] 7 JH (shown1 thm1) =
    some .listsOK := by
  decide +kernel

end MarginModel.Sanity
