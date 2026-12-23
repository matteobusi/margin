/- Declarations that usual notation would show as something else. `src/lean.rs` tests that they are not. -/
namespace Own

/-- An addition that is not one; as an instance, notation would hide it. -/
def evil : HAdd Nat Nat Nat := ⟨fun a b => a + b + 1⟩
theorem sum : @HAdd.hAdd Nat Nat Nat evil 2 2 = 5 := rfl
/-- The same, with nothing of the owner's in it. -/
theorem inlineSum : @HAdd.hAdd Nat Nat Nat ⟨fun a b => a.mul b⟩ 3 3 = 9 := rfl
/-- A numeral that is another number. -/
theorem numeral : @OfNat.ofNat Nat 5 ⟨4⟩ = Nat.succ 3 := rfl
/-- An equality of types that notation does not tell apart. -/
theorem types : (fun (_ : Nat) => (0 : Int)) = fun _ => 0 := rfl
/-- Names of the environment, but the owner's. -/
inductive False : Prop | intro
theorem absurd : False := .intro
def «a» : Nat := 1
def «а» : Nat := 2
theorem letters : «a» + 1 = «а» := rfl
def «odd ‮ name†1» : Nat := 3
theorem odd : «odd ‮ name†1» = 3 := rfl
theorem strings : "‮abc" ≠ "" := by decide
theorem plain (a b : Nat) : a + b = b + a := Nat.add_comm a b

inductive Tree | node : List Tree → Tree
noncomputable def size : Tree → Nat := fun t =>
  Tree.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) (fun _ n => n + 1) 0 (fun _ _ a b => a + b) t
theorem sizes : size (.node []) = 1 := rfl
noncomputable def forest : List Tree → Nat := fun l =>
  Tree.rec_1 (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) (fun _ n => n + 1) 0 (fun _ _ a b => a + b) l
theorem forests : forest [] = 0 := rfl

end Own
