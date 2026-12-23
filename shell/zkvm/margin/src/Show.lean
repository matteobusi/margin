/-
`lean --run Show.lean IN OUT GITHASH,... MODULE...`: writes the terms of published declarations as a person
writes Lean. IN holds the declarations (`lean.rs` makes it), and MODULE... is their environment.

A text is given only if Lean reads it back as the same term. So what notation hides, as an implicit
argument, is what a reader takes it to be. If no way to write a term passes this test, OUT has `null`,
and `margin` writes the term in full. (One case: Lean's front end does not find `rec_1`, the recursor for
a nested type.)

The declarations are data: nothing of the owner runs here. Lean's kernel checks them again; a theorem
comes without its proof, and is added as an axiom.
-/
import Lean
open Lean Meta Elab

abbrev Read := Except String

def name (j : Json) : Read Name := do
  (← j.getArr?).foldlM (init := .anonymous) fun n p =>
    match p with
    | .str s => return .str n s
    | _ => return .num n (← p.getNat?)

def names (j : Json) : Read (List Name) := do
  return (← (← j.getArr?).mapM name).toList

partial def level (j : Json) : Read Level := do
  if j == .num 0 then return .zero
  let arg (i : Nat) := do level (← j.getArrVal? i)
  match ← (← j.getArrVal? 0).getStr? with
  | "succ" => return .succ (← arg 1)
  | "max" => return .max (← arg 1) (← arg 2)
  | "imax" => return .imax (← arg 1) (← arg 2)
  | "param" => return .param (← name (← j.getArrVal? 1))
  | k => throw s!"level {k}"

/-- One node, below `depth` bound variables; `sub binders i` is its child in place `i`. -/
def node [Monad m] [MonadExceptOf String m] (j : Json) (depth : Nat) (sub : Nat → Nat → m Expr) : m Expr := do
  let at_ i : m Json := ofExcept (j.getArrVal? i)
  let child i below : m Expr := do sub below (← ofExcept (← at_ i).getNat?)
  let x := Name.mkSimple s!"x{depth}"
  match ← ofExcept (← at_ 0).getStr? with
  | "var" => return .bvar (← ofExcept (← at_ 1).getNat?)
  | "sort" => return .sort (← ofExcept (level (← at_ 1)))
  | "const" =>
    let us ← ofExcept (← at_ 2).getArr?
    return .const (← ofExcept (name (← at_ 1))) (← us.mapM fun u => ofExcept (level u)).toList
  | "app" => return .app (← child 1 0) (← child 2 0)
  | "fun" => return .lam x (← child 1 0) (← child 2 1) .default
  | "all" => return .forallE x (← child 1 0) (← child 2 1) .default
  | "let" => return .letE x (← child 1 0) (← child 2 0) (← child 3 1) (← ofExcept (← at_ 4).getBool?)
  | "nat" =>
    let digits ← ofExcept (← at_ 1).getArr?
    return .lit (.natVal (← digits.foldrM (init := 0) fun d n => return n * 256 + (← ofExcept d.getNat?)))
  | "str" => return .lit (.strVal (← ofExcept (← at_ 1).getStr?))
  | "proj" => return .proj (← ofExcept (name (← at_ 1))) (← ofExcept (← at_ 2).getNat?) (← child 3 0)
  | k => throw s!"node {k}"

/-- The term of a table, with each part once in memory. -/
def term (nodes : Json) : Read Expr := do
  let mut done : Array Expr := #[]
  for n in ← nodes.getArr? do
    let sofar := done
    done := done.push (← node n 0 fun _ i => match sofar[i]? with
      | some e => pure e
      | none => throw s!"no node {i}")
  match done.back? with
  | some e => return e
  | none => throw "a term without nodes"

/-- The same, with names of bound variables that count from the outside in. -/
partial def named (nodes : Json) : Read Expr := do
  let nodes ← nodes.getArr?
  let rec go (depth i : Nat) : StateT (Std.HashMap (Nat × Nat) Expr) Read Expr := do
    if let some e := (← get)[(depth, i)]? then return e
    let some n := nodes[i]? | throw s!"no node {i}"
    let e ← node n depth fun below c => go (depth + below) c
    modify (·.insert (depth, i) e)
    return e
  (go 0 (nodes.size - 1)).run' {}

def declaration (j : Json) : Read Declaration := do
  let get k := j.getObjVal? k
  let levelParams ← names (← get "lparams")
  let kind ← (← get "kind").getStr?
  if kind == "inductive" then
    let types ← (← (← get "types").getArr?).mapM fun t => do
      let ctors ← (← (← t.getObjVal? "ctors").getArr?).mapM fun c => do
        return { name := ← name (← c.getObjVal? "name"), type := ← term (← c.getObjVal? "type") }
      return { name := ← name (← t.getObjVal? "name"), type := ← term (← t.getObjVal? "type"), ctors := ctors.toList }
    return .inductDecl levelParams (← (← get "params").getNat?) types.toList false
  let c := { name := ← name (← get "name"), levelParams, type := ← term (← get "type") : ConstantVal }
  let value := do term (← get "value")
  match kind with
  | "theorem" => return .axiomDecl { c with isUnsafe := false }
  | "opaque" => return .opaqueDecl { c with value := ← value, isUnsafe := false, all := [c.name] }
  | "def" =>
    let hints := match ← get "hints" with
      | .str "abbrev" => .abbrev
      | .num n => .regular n.mantissa.toNat.toUInt32
      | _ => .opaque
    return .defnDecl { c with value := ← value, hints, safety := .safe, all := [c.name] }
  | k => throw s!"declaration {k}"

/-- The owner's names have the mark. -/
def ofOwner (e : Expr) : Bool :=
  (e.find? fun
    | .const n _ => n.components.any (·.toString.contains '†')
    | _ => false).isSome

/-- `e`, where an application that has an instance of the owner's is to be written with all arguments:
Lean would leave the instance out, and a reader would take it for the environment's. -/
def showInstances (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    unless e.isApp do return .done e
    let info ← getFunInfoNArgs e.getAppFn e.getAppNumArgs
    let hidden := (info.paramInfo.zip e.getAppArgs).any fun (p, a) => p.isInstImplicit && ofOwner a
    return .done (if hidden then e.setPPExplicit true else e))

/-- Ways to write a term, the shortest first: options, whether to show the owner's instances, and
whether this is the usual notation. -/
def ways : List (List Name × Bool × Bool) := [
  ([], false, true),
  ([`pp.numericTypes], false, true),
  ([`pp.numericTypes], true, true),
  ([`pp.numericTypes, `pp.funBinderTypes], true, true),
  ([`pp.numericTypes, `pp.funBinderTypes, `pp.analyze], false, true),
  ([`pp.numericTypes, `pp.funBinderTypes, `pp.universes], true, true),
  ([`pp.numericTypes, `pp.funBinderTypes, `pp.universes, `pp.explicit], false, false)]

/-- `e` as text, if Lean reads the text as `e`. `type`: what a reader knows of the type of `e`. -/
def write (e : Expr) (levels : List Name) (type : Option Expr) : MetaM (Option (String × Bool)) := do
  for (more, instances, usual) in ways do
    let options (o : Options) :=
      ([`pp.proofs, `pp.deepTerms] ++ more).foldl (·.insert · (.ofBool true)) o
        |>.insert `pp.maxSteps (.ofNat 200000)
    let text ← observing? <| withCurrHeartbeats do
      let marked ← if instances then showInstances e else pure e
      let s := (← withOptions options (ppExpr marked)).pretty 100
      let stx ← ofExcept (Parser.runParserCategory (← getEnv) `term s)
      let back ← Term.TermElabM.run' <| Term.withLevelNames levels <| Term.withoutErrToSorry do
        let back ← match type with
          | some t => Term.elabTermEnsuringType stx t
          | none => Term.elabType stx
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars back
      if back.hasMVar || back.hasSorry then throwError "not all is known"
      unless back == e || (← withTransparency .instances (isDefEq back e)) do throwError "another term"
      return s
    if let some s := text then return some (s, usual)
  return none

/-- The terms of a declaration, in the order in which `show.rs` writes them; each with its type, if it
is a value. -/
def terms (j : Json) : Read (Array (Json × Option Json)) := do
  if let .ok types := j.getObjVal? "types" then
    let mut out := #[]
    for t in ← types.getArr? do
      out := out.push (← t.getObjVal? "type", none)
      for c in ← (← t.getObjVal? "ctors").getArr? do
        out := out.push (← c.getObjVal? "type", none)
    return out
  let type ← j.getObjVal? "type"
  return #[(type, none)] ++ (match j.getObjVal? "value" with
    | .ok v => #[(v, some type)]
    | _ => #[])

def main (args : List String) : IO Unit := do
  let input :: output :: githashes :: modules := args
    | throw <| .userError "usage: lean --run Show.lean IN OUT GITHASH,... MODULE..."
  unless (githashes.splitOn ",").contains Lean.githash do
    throw <| .userError s!"this is Lean {Lean.versionString} ({Lean.githash}), not {githashes} of the environment"
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let mut env ← importModules (modules.toArray.map ({ module := ·.toName })) {} (loadExts := true)
  let file ← IO.FS.readFile input
  let decls ← IO.ofExcept (do (← Json.parse file).getArr?)
  -- In an order in which each comes after those that it mentions.
  for j in decls do
    let d ← IO.ofExcept (declaration j)
    try env := (← (addDecl d).toIO { fileName := "", fileMap := default } { env }).2.env
    catch e => throw <| .userError s!"Lean's kernel refuses {(← IO.ofExcept (j.getObjVal? "id")).compress}: {e}"
  let run (x : MetaM (Option (String × Bool))) : IO (Option (String × Bool)) := do
    let core := { fileName := "", fileMap := default, maxRecDepth := 4000, maxHeartbeats := 20000 * 1000 }
    try return (← (x.run' {}).toIO core { env }).1 catch _ => return none
  let mut out := #[]
  for j in decls do
    let levels ← IO.ofExcept (do names (← j.getObjVal? "lparams"))
    let small ← IO.ofExcept (do (← j.getObjVal? "small").getArr?)
    let mut texts := #[]
    for (t, type) in ← IO.ofExcept (terms j), small in small do
      let text ← if small == .bool true then
          run (do write (← ofExcept (named t)) levels (← type.mapM fun t => ofExcept (named t)))
        else pure none
      texts := texts.push <| match text with
        | some (s, usual) => .arr #[.str s, .bool usual]
        | none => .null
    out := out.push (Json.mkObj [("id", ← IO.ofExcept (j.getObjVal? "id")), ("texts", .arr texts)])
  IO.FS.writeFile output (Json.arr out).compress
