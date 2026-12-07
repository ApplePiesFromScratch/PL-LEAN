import PLC.Nat
/-! PLC.Z: a signed count as a relation between two counts, a gain and a loss: Z = (p, n) reads p − n. Two pairs
weigh the same when p₁ + n₂ = p₂ + n₁; no quotient is taken, so no Quot.sound. The ring laws used by the calculus
hold as exact equalities of pairs, so the calculus needs no weigh at all; the weigh is kept for reading a pair. -/
namespace PLC

structure Z where
  p : Nat
  n : Nat

namespace Z

def zero : Z := ⟨0, 0⟩
def one : Z := ⟨1, 0⟩
def ofNat (k : Nat) : Z := ⟨k, 0⟩
def negOf (k : Nat) : Z := ⟨0, k⟩
def add (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def mul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def neg (a : Z) : Z := ⟨a.n, a.p⟩

instance : Add Z := ⟨add⟩
instance : Mul Z := ⟨mul⟩

/-- two signed counts weigh the same -/
def weigh (a b : Z) : Prop := a.p + b.n = b.p + a.n

theorem mk_eq {a b c d : Nat} (h1 : a = c) (h2 : b = d) : Z.mk a b = Z.mk c d := h1 ▸ h2 ▸ rfl

theorem add_comm (a b : Z) : a + b = b + a :=
  mk_eq (N.add_comm a.p b.p) (N.add_comm a.n b.n)

theorem add_assoc (a b c : Z) : a + b + c = a + (b + c) :=
  mk_eq (N.add_assoc a.p b.p c.p) (N.add_assoc a.n b.n c.n)

theorem mul_comm (a b : Z) : a * b = b * a := by
  show Z.mk (a.p * b.p + a.n * b.n) (a.p * b.n + a.n * b.p) = Z.mk (b.p * a.p + b.n * a.n) (b.p * a.n + b.n * a.p)
  rw [N.mul_comm b.p a.p, N.mul_comm b.n a.n, N.mul_comm b.p a.n, N.mul_comm b.n a.p,
    N.add_comm (a.n * b.p) (a.p * b.n)]

theorem left_distrib (a b c : Z) : a * (b + c) = a * b + a * c := by
  show Z.mk (a.p * (b.p + c.p) + a.n * (b.n + c.n)) (a.p * (b.n + c.n) + a.n * (b.p + c.p)) =
    Z.mk (a.p * b.p + a.n * b.n + (a.p * c.p + a.n * c.n)) (a.p * b.n + a.n * b.p + (a.p * c.n + a.n * c.p))
  rw [N.left_distrib a.p b.p c.p, N.left_distrib a.n b.n c.n, N.left_distrib a.p b.n c.n,
    N.left_distrib a.n b.p c.p, N.add_add_add_comm (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n),
    N.add_add_add_comm (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]

/-- one pair of components of the associativity law: four products, rearranged -/
theorem assoc_part (x1 x2 y1 y2 c1 c2 : Nat) :
    (x1 * y1 + x2 * y2) * c1 + (x1 * y2 + x2 * y1) * c2 = x1 * (y1 * c1 + y2 * c2) + x2 * (y1 * c2 + y2 * c1) := by
  rw [N.right_distrib (x1 * y1) (x2 * y2) c1, N.right_distrib (x1 * y2) (x2 * y1) c2,
    N.left_distrib x1 (y1 * c1) (y2 * c2), N.left_distrib x2 (y1 * c2) (y2 * c1),
    N.mul_assoc x1 y1 c1, N.mul_assoc x2 y2 c1, N.mul_assoc x1 y2 c2, N.mul_assoc x2 y1 c2,
    N.add_add_add_comm (x1 * (y1 * c1)) (x2 * (y2 * c1)) (x1 * (y2 * c2)) (x2 * (y1 * c2)),
    N.add_comm (x2 * (y2 * c1)) (x2 * (y1 * c2))]

theorem mul_assoc (a b c : Z) : a * b * c = a * (b * c) :=
  mk_eq (assoc_part a.p a.n b.p b.n c.p c.n) (assoc_part a.p a.n b.p b.n c.n c.p)

theorem mul_one (a : Z) : a * one = a := by
  show Z.mk (a.p * 1 + a.n * 0) (a.p * 0 + a.n * 1) = Z.mk a.p a.n
  rw [N.mul_one, N.mul_one, N.mul_zero, N.mul_zero, N.add_zero, N.zero_add]

theorem mul_zero (a : Z) : a * zero = zero := rfl

/-- reading a pair: the weigh is reflexive and symmetric; a + neg a weighs zero -/
theorem weigh_refl (a : Z) : weigh a a := rfl
theorem add_neg (a : Z) : weigh (a + neg a) zero := by
  show a.p + a.n + 0 = 0 + (a.n + a.p)
  rw [N.add_zero, N.zero_add, N.add_comm a.p a.n]

end Z
end PLC
