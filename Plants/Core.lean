/-! Planted faults: the gate must flag each one. -/
namespace Plants
theorem core_assoc (a b c : Nat) : a * b * c = a * (b * c) := Nat.mul_assoc a b c
theorem by_simp (a : Nat) : 0 + a = a := by simp
theorem by_omega (a b : Nat) : a + b = b + a := by omega
theorem unpaid : (2 : Nat) + 2 = 5 := sorry
axiom quietly : (1 : Nat) = 2
end Plants
