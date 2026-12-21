/-
# Sanity checks: the verifier algorithm runs

`Algorithms.verify` on the honest receipt of `Sanity/Honest.lean` accepts; on the same
receipt with a revoked image, without the signature, with expired lists, with an empty
kernel policy, or with an image listed twice, it names the failing check. With
`--recheck` (no manifest), it accepts if the image and the environment are pinned, and
refuses otherwise; a revocation in any list wins over a pinned entry.
-/
module

public import MarginModel.Sanity.Honest
public import MarginModel.Concrete.Algorithms.Verifier

@[expose] public section

namespace MarginModel.Sanity

open MarginModel Algorithms

example : verify P Hash.mk V0 0 L0 [.sig 2 (.lists L0)] 7 JH (shown1 thm1) = none := by
  decide +kernel

example : verify P Hash.mk V0 0 L0 [] 7 JH (shown1 thm1) = some .signed := by
  decide +kernel

example : verify P Hash.mk V0 0 { L0 with checkers := L0.checkers.map ({ · with status := .revoked }) }
    [.sig 2 (.lists { L0 with checkers := L0.checkers.map ({ · with status := .revoked }) })]
    7 JH (shown1 thm1) = some .imageListed := by
  decide +kernel

example : verify P Hash.mk V0 1 L0 [.sig 2 (.lists L0)] 7 JH (shown1 thm1) = some .recent := by
  decide +kernel

example : verify P Hash.mk { V0 with require := [] } 0 L0 [] 7 JH (shown1 thm1) = some .configOK := by
  decide +kernel

/-- `--recheck` (`VR`): no manifest, no signature; the image and the environment the
operator computed again are pinned. -/
example : verify P Hash.mk VR 0 L0 [] 7 JH (shown1 thm1) = none := by
  decide +kernel

example : verify P Hash.mk { VR with pinnedEnvs := [] } 0 L0 [] 7 JH (shown1 thm1) = some .envListed := by
  decide +kernel

/-- A revocation wins over a pin: Margin's signed lists revoke image `7`, which the
verifier pinned as accepted. -/
def L7r : TrustLists := { L0 with checkers := L0.checkers.map ({ · with status := .revoked }) }

example : verify P Hash.mk { V0 with pinnedImages := VR.pinnedImages } 0 L7r [.sig 2 (.lists L7r)] 7 JH
    (shown1 thm1) = some .imageListed := by
  decide +kernel

/-- And with `--recheck`, an unsigned list that revokes the image also refuses it. -/
example : verify P Hash.mk VR 0 L7r [] 7 JH (shown1 thm1) = some .imageListed := by
  decide +kernel

example : verify P Hash.mk V0 0 { L0 with checkers := L0.checkers ++ L0.checkers }
    [.sig 2 (.lists { L0 with checkers := L0.checkers ++ L0.checkers })] 7 JH (shown1 thm1) =
    some .listsOK := by
  decide +kernel

end MarginModel.Sanity
