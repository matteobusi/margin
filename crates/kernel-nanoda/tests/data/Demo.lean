/-- A private helper: its proof must stay hidden. -/
theorem secret_helper (a b : Nat) : a + b = b + a := Nat.add_comm a b

def double (n : Nat) : Nat := n + n

/-- The claim. -/
theorem double_comm (a b : Nat) : double (a + b) = double (b + a) := by
  rw [secret_helper]

theorem bad_claim : 1 = 1 := sorry
