/-! PLC.N: counting, proved by induction from Lean's kernel alone. No core arithmetic lemma is used: several of them
(Nat.mul_assoc among them) are proved through `eq_self : (a = a) = True`, which costs propext. Each law here is a
rule that holds because of how + and * are built, and its proof shows that building. -/
namespace PLC.N

theorem add_zero (n : Nat) : n + 0 = n := rfl

theorem zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zero_add n)

theorem succ_add (m : Nat) : ∀ n : Nat, (m + 1) + n = (m + n) + 1
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (succ_add m n)

theorem add_comm (m : Nat) : ∀ n : Nat, m + n = n + m
  | 0 => (zero_add m).symm
  | n + 1 => (congrArg Nat.succ (add_comm m n)).trans (succ_add n m).symm

theorem add_assoc (a b : Nat) : ∀ c : Nat, a + b + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (add_assoc a b c)

theorem add_right_comm (a b c : Nat) : a + b + c = a + c + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem add_add_add_comm (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

theorem mul_zero (n : Nat) : n * 0 = 0 := rfl

theorem zero_mul : ∀ n : Nat, 0 * n = 0
  | 0 => rfl
  | n + 1 => zero_mul n

theorem succ_mul (m : Nat) : ∀ n : Nat, (m + 1) * n = m * n + n
  | 0 => rfl
  | n + 1 => by
    show (m + 1) * n + (m + 1) = m * n + m + (n + 1)
    rw [succ_mul m n]
    show (m * n + n + m) + 1 = (m * n + m + n) + 1
    rw [add_right_comm (m * n) n m]

theorem mul_comm (m : Nat) : ∀ n : Nat, m * n = n * m
  | 0 => (zero_mul m).symm
  | n + 1 => by
    show m * n + m = (n + 1) * m
    rw [succ_mul, mul_comm m n]

theorem mul_one (n : Nat) : n * 1 = n := zero_add n
theorem one_mul (n : Nat) : 1 * n = n := (mul_comm 1 n).trans (mul_one n)

theorem left_distrib (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 => by
    show a * (b + c) + a = a * b + (a * c + a)
    rw [left_distrib a b c, add_assoc]

theorem right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [mul_comm (a + b) c, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    show a * b * c + a * b = a * (b * c + b)
    rw [left_distrib, mul_assoc a b c]

theorem add_right_cancel (a b : Nat) : ∀ k : Nat, a + k = b + k → a = b
  | 0, h => h
  | k + 1, h => add_right_cancel a b k (Nat.succ.inj h)

theorem add_left_cancel (k a b : Nat) (h : k + a = k + b) : a = b :=
  add_right_cancel a b k ((add_comm a k).trans (h.trans (add_comm k b)))

end PLC.N
