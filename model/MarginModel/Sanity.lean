/-
# Margin's protocol: sanity checks

The properties are not vacuous: their hypotheses can all hold at once.

* `A2_satisfiable`: a hash function with the properties of A2 exists.
* `honest_execution`: an honest execution in which a verifier accepts a public receipt
  with an opened leaf; `verifier_sound` applies to it.
-/
import MarginModel.Properties
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Nat.Pairing
import StrandsLean.Common.SanityTactics

namespace MarginModel.Sanity

open MarginModel StrandsLean Node Bundle

/-! ## A2 can hold -/

/-- An injective code for entries. -/
def encEntry (e : Entry) : ℕ := Encodable.encode (e.name, e.stmt, e.body, e.isThm, e.axioms)

theorem encEntry_inj : Function.Injective encEntry := by
  intro a b h
  have := Encodable.encode_injective (α := ℕ × ℕ × Option ℕ × Bool × List ℕ) h
  cases a; cases b; simp_all

/-- A hash for interface trees: leaves, nodes and the empty tree in disjoint residues
modulo 3. -/
def hash : HashFn where
  leaf e := 3 * encEntry e
  node a b := 3 * Nat.pair a b + 1
  empty := 2
  leaf_inj _ _ h := encEntry_inj (by simp at h; exact h)
  node_inj h := Nat.pair_eq_pair.mp (by omega)
  leaf_ne_node _ _ _ := by omega
  empty_ne_node _ _ := by omega
  empty_ne_leaf _ := by omega

theorem A2_satisfiable : Nonempty HashFn := ⟨hash⟩

/-! ## An honest execution

Owner `1` proves a public module with one theorem `d0`, with kernels `0` and `1`, over
environment `5`, with image `7`. List signer `2` signs lists that accept image `7` and environment `5`.
Nobody is compromised. A verifier that trusts signer `2` (threshold 1) and requires kernels
`0` and `1` receives the signed lists and the receipt, and opens the leaf of `d0`. -/

def P : Params := { Accepts := fun _ _ _ _ ↦ True, AxOK := fun _ ↦ True, H := hash }
def d0 : Decl := { name := 1, stmt := 2, body := 3, isThm := true, axioms := [] }
def inp0 : Input :=
  { env := 5, user := [d0], kernels := [0, 1], deps := [], owner := 1, module := 0,
    isPublic := true }
def J0 : Journal := out P 7 inp0
def L0 : TrustLists := { sequence := 0, checkers := [(7, [0])], envs := [5] }
def V0 : Policy := { signers := [2], threshold := 1, minSeq := 0, require := [[0], [1]] }
def leaves0 : List (Entry × Path) := [(entryOf true d0, [(false, hash.empty)])]

def KP0 : ℕ → Prop := fun _ ↦ False
def Ap0 (a : ℕ) (m : Msg) : Prop := (a = 2 ∧ m = .lists L0) ∨ (a = 1 ∧ m = .jr J0)
def Good0 (i : ℕ) : Prop := i = 7
def GoodEnv0 (e : ℕ) : Prop := e = 5

/-- The private witness: the owner's approval of the final journal. -/
def x0 : Msg := .sig 1 (.jr J0)

abbrev s1 : Strand := (1, [⊕ .lists L0])
abbrev s2 : Strand := (2, [⊖ .lists L0, ⊕ .sig 2 (.lists L0)])
abbrev s3 : Strand := (3, [⊕ .data 0])
abbrev s4 : Strand := (4, [⊖ .data 0, ⊕ .zk 7 (.jr J0)])
abbrev s5 : Strand := (5, [⊖ .sig 2 (.lists L0), ⊖ .zk 7 (.jr J0)])

/-- The attacker says the lists; signer `2` signs them; the prover gets a dummy public
input and publishes its receipt; the verifier receives the signature and the receipt. -/
def B0 : Bundle Strand where
  nodes := [⟨s1, 0⟩, ⟨s2, 0⟩, ⟨s2, 1⟩, ⟨s3, 0⟩, ⟨s4, 0⟩, ⟨s4, 1⟩, ⟨s5, 0⟩, ⟨s5, 1⟩].reverse
  intra := [(⟨s2, 0⟩, ⟨s2, 1⟩), (⟨s4, 0⟩, ⟨s4, 1⟩), (⟨s5, 0⟩, ⟨s5, 1⟩)].reverse
  inter := [(⟨s1, 0⟩, ⟨s2, 0⟩), (⟨s3, 0⟩, ⟨s4, 0⟩), (⟨s2, 1⟩, ⟨s5, 0⟩),
            (⟨s4, 1⟩, ⟨s5, 1⟩)].reverse

theorem run0 : (guest P Good0).Run 7 (.pair (.data 0) x0) (.jr J0) := by
  refine ⟨trivial, fun _ ↦ ⟨J0, rfl, inp0, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [inp0, P, x0]

theorem B0_bundle : IsBundle B0 := by ind_bundle

theorem B0_space : BundleInSS B0 (Space (guest P Good0) KP0 Ap0) := by
  intro n hn
  simp only [Bundle.mem_def, B0, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact .inr (.verifier _ _ _ _)
    | exact .inl (.data _ _)
    | exact .inl (.lists _ _)
    | exact .inr (.approve _ _ _ (.inl ⟨rfl, rfl⟩))
    | exact .inr (.prover 7 (.data 0) x0 (.jr J0) 4 run0
        (fun a m h ↦ by simp [x0] at h; exact .inr ⟨h.1, h.2⟩) (by simp [x0]))

theorem accepts0 : VAccepts P V0 L0 (.sig 2 (.lists L0)) 7 J0 leaves0 := by
  refine ⟨⟨[2], by simp, by simp [V0], by simp [V0], by simp⟩, by simp [V0, L0],
    ⟨[0], by simp [L0]⟩, by simp [J0, out, inp0, L0], by simp [J0, out, inp0],
    by simp [V0, J0, out, inp0], ?_⟩
  simp [leaves0, HashFn.climb, J0, out, inp0, HashFn.root, Tree.ofList, P]

/-- **`verifier_sound` is not vacuous**: all its hypotheses hold in `B0`. -/
theorem honest_execution :
    Good0 7 ∧ GoodEnv0 J0.env ∧
    TreeOK P 7 KP0 Ap0 J0.kernels J0.uses J0 ∧
    (∀ c ∈ V0.require, ∃ k ∈ c, TreeOK P 7 KP0 Ap0 [k] J0.uses J0) ∧
    (¬ KP0 J0.owner → Ap0 J0.owner (.jr J0)) ∧
    ∃ inp : Input, J0 = out P 7 inp ∧
      (∀ k ∈ J0.kernels, P.Accepts k inp.env inp.deps inp.user) ∧
      ∀ e ∈ leaves0, ∃ d ∈ inp.user, e.1 = entryOf true d ∧ P.AxOK d :=
  Properties.verifier_sound (GoodEnv := GoodEnv0) ⟨B0_bundle, B0_space⟩ V0
    (fun S _ _ h ↦ by cases S with
      | nil => simp [V0]
      | cons s _ => exact (h s (by simp)).elim)
    (fun s L hs hap ↦ by
      simp only [Ap0] at hap
      rcases hap with ⟨-, h⟩ | ⟨-, h⟩
      · cases h; simp [ListOK, L0, Good0, GoodEnv0]
      · cases h)
    L0 _ 7 5 J0 leaves0 (by decide) accepts0

/-! ## The kernel policy is a conjunction of clauses

With clauses `[[0], [1]]`, a journal that lists only kernel `0` is refused; with `[[0, 1]]`
it passes. -/

example : ¬ ∀ c ∈ [[0], [1]], ∃ k ∈ c, k ∈ [0] := by decide
example : ∀ c ∈ [[0, 1]], ∃ k ∈ c, k ∈ [0] := by decide

end MarginModel.Sanity
