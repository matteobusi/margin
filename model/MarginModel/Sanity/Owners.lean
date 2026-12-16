/-
# Sanity checks: two owners and a block

Owner `3`'s module declares a block `T`, one declaration that defines two names (`600`,
its key, and `601`, as a type and its constructor), and `L : 601 = 1`. Owner `1` cites it
with `3`'s approval: it opens the block and `L` (`L` mentions `601`, which the block
defines: closure is per name) and declares its own theorem. Every check of both runs
holds, and the final journal lists owner `3`'s module in `uses`.
-/
import MarginModel.Sanity.Capture

namespace MarginModel.Sanity

open MarginModel

def blockT : Decl := { defn 600 (.num 1) with aux := [601] }
def lT : Decl := thm 602 (.const 601) (.num 1)
def modT : Input :=
  { privRun 3 with
    module := 5
    user := [blockT, lT]
    exports := [602]
    iface := [blockT, lT].map meaning }

def pathT0 : Path := [(false, hash.root (Tree.ofList [.priv (s0 1) (meaning lT)]))]
def pathT1 : Path := [(true, hash.leaf (.priv (s0 0) (meaning blockT))), (false, hash.empty)]

def finalT : Input :=
  { base with
    deps := [out P modT]
    opened := [openAt (out P modT) blockT 0 pathT0, openAt (out P modT) lT 1 pathT1]
    user := [thm2]
    exports := [2]
    iface := [thm2].map meaning }

/-- The final run's witness: `T`'s receipt, owner `3`'s `cite` approval, owner `1`'s
`publish` approval. -/
def wT : Msg :=
  .pair (.pair (.zk 7 (.jr (out P modT))) (.sig 3 (approval .cite (out P modT))))
    (.sig 1 (approval .publish (out P finalT)))

theorem modT_checks : ∀ c : Check, c.holds P (.data 0) modT := by
  have : ∀ c : Check, True → c.holds P (.data 0) modT := by run_checks
  exact fun c ↦ this c trivial

theorem finalT_checks : ∀ c : Check, c.holds P wT finalT := by
  have : ∀ c : Check, True → c.holds P wT finalT := by run_checks
  exact fun c ↦ this c trivial

/-- Owner `3` is in `uses`. -/
theorem finalT_uses : ((out P modT).iface, 5, 3) ∈ (out P finalT).uses := by
  simp [out, finalT, usesOf, modT, privRun, base]

end MarginModel.Sanity
