/-! `tree.ndjson`: two nested blocks, one of them with two types. Made with Lean 4.36.0:
`lean -o Tree.olean Tree.lean && LEAN_PATH=. leanexport Tree -- Tree Left > tree.ndjson`. -/
inductive Tree where
  | node : List Tree → Option Tree → Tree

mutual
inductive Left where
  | mk : List Right → Left
inductive Right where
  | mk : Array Left → Right
end
