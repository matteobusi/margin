/-
`lean --run Theorems.lean MODULE...`: the theorems that somebody wrote in these modules, one on each
line: the name as Lean reads it, a tab, and the name without `«»`. Not the private ones, and not those
that Lean makes for its own use.
-/
import Lean
open Lean

def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := modules.map String.toName
  let env ← importModules (modules.map ({ module := · })).toArray {} (loadExts := false)
  for m in modules do
    let some i := env.getModuleIdx? m | throw <| .userError s!"no module {m}"
    for n in env.header.moduleData[i]!.constNames do
      let some (.thmInfo _) := env.find? n | continue
      if isPrivateName n || n.isInternalDetail then continue
      if (declRangeExt.find? (level := .server) env n).isNone then continue
      IO.println s!"{n}\t{n.toString (escape := false)}"
