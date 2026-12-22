/-
`lean --run Check.lean EXPORT`: Lean's kernel checks every declaration of an export again, in an
environment that starts empty. Then this prints, for each declaration of that environment, in the
export's order, the names that the kernel added for it and the axioms that it needs. It is the
second tool of `docs/trust-lists-v2.md` ("Axiom sets"): it shares no code with `margin-lists`,
which compares.
-/
import Lean.Replay
import LeanExport.Parse
open Lean

/-- A name as its parts: `["Nat", "rec_1"]`, `["_private", "M", 0, "x"]`. -/
def parts : Name → Array Json
  | .anonymous => #[]
  | .str p s => (parts p).push s
  | .num p n => (parts p).push n

def names (l : List Name) : Json := .arr (l.map (.arr ∘ parts)).toArray

/-- The constants that the kernel has for `c`, besides its own name: if `c` is the first name of a
declaration, the names of all of it; otherwise nothing. -/
def declared (find : Name → IO ConstantInfo) (c : Name) : IO (List Name) := do
  match ← find c with
  | .inductInfo v =>
    if v.all.head? != some c then return []
    let ctors ← v.all.mapM fun t => return (← find t).inductiveVal!.ctors
    let nested := (List.range v.numNested).map fun i => c.str s!"rec_{i + 1}"
    return v.all ++ ctors.flatten ++ v.all.map (·.str "rec") ++ nested
  | .quotInfo _ => return if c == `Quot then [`Quot, `Quot.mk, `Quot.lift, `Quot.ind] else []
  | .ctorInfo _ | .recInfo _ => return []
  | _ => return [c]

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| .userError "usage: lean --run Check.lean EXPORT"
  let export_ ← IO.FS.withFile file .read (LeanExport.parseStream <| .ofHandle ·)
  -- The kernel adds the four constants of `Quot` at once.
  let given := [`Quot.mk, `Quot.lift, `Quot.ind].foldl (·.erase ·) export_.constMap
  let kernel ← (← mkEmptyEnvironment).toKernelEnv.replay given
  let find c := match kernel.find? c with
    | some x => pure x
    | none => throw <| IO.userError s!"the kernel did not check {c}"
  for c in [`Quot, `Quot.mk, `Quot.lift, `Quot.ind] do
    if export_.constMap[c]? != kernel.find? c then throw <| .userError s!"not the kernel's {c}"
  IO.println <| (Json.mkObj [("githash", Lean.githash)]).compress
  let mut axioms : Std.HashMap Name NameSet := {}
  let mut count := 0
  for c in export_.constOrder do
    let all ← declared find c
    if all.isEmpty then continue
    let mut needs : NameSet := {}
    for n in all do
      let x ← find n
      if x matches .axiomInfo _ then needs := needs.insert n
      for m in x.getUsedConstantsAsSet do
        unless all.contains m do
          let some a := axioms[m]? | throw <| .userError s!"{n} comes before {m}"
          needs := a.foldl .insert needs
    for n in all do axioms := axioms.insert n needs
    count := count + all.length
    IO.println <| (Json.mkObj [("names", names all), ("axioms", names needs.toList)]).compress
  -- The kernel has these names and no others.
  let has := kernel.constants.fold (fun n _ _ => n + 1) 0
  if has != count then throw <| .userError s!"{count} names, but the kernel has {has}"
