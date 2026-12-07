import PLCTac
import PLC.Z
/-! PLC.ZDiv: signed counts have no zero divisors: if neither x nor y weighs zero, x·y does not weigh zero.
A pair weighs zero when its gain equals its loss. -/
namespace PLC
namespace Z

def still (x : Z) : Prop := x.p = x.n
instance (x : Z) : Decidable (still x) := Nat.decEq _ _

theorem succ_ne_zero (n : Nat) : n + 1 ≠ 0 := fun h => Nat.noConfusion h

theorem split : ∀ p n : Nat, p ≠ n → (∃ a, p = n + (a + 1)) ∨ (∃ a, n = p + (a + 1))
  | 0, 0, h => absurd rfl h
  | 0, m + 1, _ => Or.inr ⟨m, (N.zero_add (m + 1)).symm⟩
  | p + 1, 0, _ => Or.inl ⟨p, (N.zero_add (p + 1)).symm⟩
  | p + 1, m + 1, h =>
    match split p m (fun e => h (congrArg Nat.succ e)) with
    | Or.inl ⟨a, e⟩ => Or.inl ⟨a, by rw [e]; plring⟩
    | Or.inr ⟨a, e⟩ => Or.inr ⟨a, by rw [e]; plring⟩

/-- (a+1)(b+1) is never zero -/
theorem prod_succ_ne_zero (a b : Nat) : (a + 1) * (b + 1) ≠ 0 := by
  show (a + 1) * b + a + 1 ≠ 0
  exact succ_ne_zero _

theorem cancel_gap {X Y K : Nat} (h : X = Y) (e : X = Y + K) : K = 0 :=
  (N.add_left_cancel Y K 0 (e.symm.trans h)).trans rfl

theorem no_zero_div {x y : Z} (hx : ¬ still x) (hy : ¬ still y) : ¬ still (x * y) := by
  intro h
  have h' : x.p * y.p + x.n * y.n = x.p * y.n + x.n * y.p := h
  cases split x.p x.n hx with
  | inl ex =>
    obtain ⟨a, ea⟩ := ex
    cases split y.p y.n hy with
    | inl ey =>
      obtain ⟨b, eb⟩ := ey
      rw [ea, eb] at h'
      exact prod_succ_ne_zero a b (cancel_gap h' (by plring))
    | inr ey =>
      obtain ⟨b, eb⟩ := ey
      rw [ea, eb] at h'
      exact prod_succ_ne_zero a b (cancel_gap h'.symm (by plring))
  | inr ex =>
    obtain ⟨a, ea⟩ := ex
    cases split y.p y.n hy with
    | inl ey =>
      obtain ⟨b, eb⟩ := ey
      rw [ea, eb] at h'
      exact prod_succ_ne_zero a b (cancel_gap h'.symm (by plring))
    | inr ey =>
      obtain ⟨b, eb⟩ := ey
      rw [ea, eb] at h'
      exact prod_succ_ne_zero a b (cancel_gap h' (by plring))

end Z
end PLC
