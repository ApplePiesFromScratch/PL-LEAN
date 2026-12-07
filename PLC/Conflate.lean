import PLC.Learn
/-! PLC.Conflate: places where two operations agree on a narrow alphabet and differ on a wider one. Each item has
an agreement proof (general where it can be, enumerated where noted) and a witness of difference. Reading the
agreement as identity of the operations is the error; the witness shows where it breaks. -/
namespace PLC
namespace Z
theorem zero_mul (a : Z) : zero * a = zero := by
  show Z.mk (0 * a.p + 0 * a.n) (0 * a.n + 0 * a.p) = Z.mk 0 0
  rw [N.zero_mul, N.zero_mul]
end Z

namespace K

-- K1: AND as product vs min, letters in halves (0, 1, 2 for 0, 1/2, 1); product read in quarters
def andMul (a b : Nat) : Nat := a * b
def andMin (a b : Nat) : Nat := 2 * (if a ≤ b then a else b)
theorem k1_agree_binary : ∀ a, a < 3 → ∀ b, b < 3 → a ≠ 1 → b ≠ 1 → andMul a b = andMin a b := by decide
theorem k1_differ_half : andMul 1 1 ≠ andMin 1 1 := by decide

-- K2: truncated vs signed subtraction
theorem succ_sub_succ (n : Nat) : ∀ m, (n + 1) - (m + 1) = n - m
  | 0 => rfl
  | m + 1 => congrArg Nat.pred (succ_sub_succ n m)
theorem add_sub_cancel (a : Nat) : ∀ k, (a + k) - k = a
  | 0 => rfl
  | k + 1 => (succ_sub_succ (a + k) k).trans (add_sub_cancel a k)
theorem k2_agree (a k : Nat) : Z.weigh (Z.ofNat ((a + k) - k)) (Z.ofNat (a + k) + Z.neg (Z.ofNat k)) := by
  show (a + k) - k + (0 + k) = a + k + 0 + 0
  rw [add_sub_cancel, N.zero_add]
  rfl
theorem k2_differ : ¬ Z.weigh (Z.ofNat (2 - 5)) (Z.ofNat 2 + Z.neg (Z.ofNat 5)) := by decide

-- K3: 8-bit wrapping vs counting
def wrap8 (a b : Nat) : Nat := if a + b < 256 then a + b else a + b - 256
theorem k3_agree (a b : Nat) (h : a + b < 256) : wrap8 a b = a + b := by
  show (if a + b < 256 then a + b else a + b - 256) = a + b
  rw [if_pos h]
theorem k3_differ : wrap8 200 100 ≠ 200 + 100 := by decide

-- K4: exact rotations (cos, sin as signed counts, scaled). 2D: composition commutes, exactly.
def rot (a b : Z × Z) : Z × Z := (a.1 * b.1 + Z.neg (a.2 * b.2), a.2 * b.1 + a.1 * b.2)
theorem k4_plane_commutes (a b : Z × Z) : rot a b = rot b a := by
  show (a.1 * b.1 + Z.neg (a.2 * b.2), a.2 * b.1 + a.1 * b.2) = (b.1 * a.1 + Z.neg (b.2 * a.2), b.2 * a.1 + b.1 * a.2)
  rw [Z.mul_comm b.1 a.1, Z.mul_comm b.2 a.2, Z.mul_comm b.2 a.1, Z.mul_comm b.1 a.2, Z.add_comm (a.1 * b.2)]
-- 3D: rows and columns of Rx = [[5,0,0],[0,3,-4],[0,4,3]] and Rz = [[3,-4,0],[4,3,0],[0,0,5]]
def dot3 (u v : Z × Z × Z) : Z := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
def i (k : Nat) : Z := Z.ofNat k
def m (k : Nat) : Z := Z.negOf k
/-- entry (0,1) of Rx·Rz (row 0 of Rx, column 1 of Rz) and of Rz·Rx (row 0 of Rz, column 1 of Rx) -/
theorem k4_space_differs :
    Z.weigh (dot3 (i 5, i 0, i 0) (m 4, i 3, i 0)) (m 20) ∧
    Z.weigh (dot3 (i 3, m 4, i 0) (i 0, i 3, i 4)) (m 12) ∧
    ¬ Z.weigh (dot3 (i 5, i 0, i 0) (m 4, i 3, i 0)) (dot3 (i 3, m 4, i 0) (i 0, i 3, i 4)) := by decide

-- K5: rate of a product read as the product of rates, vs mix
def prodRates (a b : R) : Z := a.r * b.r
theorem k5_agree_still (a b : R) (ha : a.r = Z.zero) (hb : b.r = Z.zero) :
    prodRates a b = Z.zero ∧ (R.mix a b).r = Z.zero := by
  refine ⟨?_, ?_⟩
  · show a.r * b.r = Z.zero
    rw [ha, Z.zero_mul]
  · show a.r * b.v + a.v * b.r = Z.zero
    rw [ha, hb, Z.zero_mul, Z.mul_zero]
    rfl
theorem k5_differ : ¬ Z.weigh (prodRates ⟨i 3, i 1⟩ ⟨i 3, i 1⟩) (R.mix ⟨i 3, i 1⟩ ⟨i 3, i 1⟩).r := by decide

-- K6: Simpson. Counts (success, total): A small 81/87, A large 192/263, B small 234/270, B large 55/80
theorem k6_each_group_A : 81 * 270 > 234 * 87 ∧ 192 * 80 > 55 * 263 := by decide
theorem k6_total_B : (81 + 192) * (270 + 80) < (234 + 55) * (87 + 263) := by decide

-- K7: one unit, two operations. Unit exponents (kg, m, s).
def energyUnit : Int × Int × Int := (1, 2, -2)   -- force (1,1,-2) times length (0,1,0), by dot
def torqueUnit : Int × Int × Int := (1, 2, -2)   -- force times length, by cross
def cross (u v : Z × Z × Z) : Z × Z × Z :=
  (u.2.1 * v.2.2 + Z.neg (u.2.2 * v.2.1), u.2.2 * v.1 + Z.neg (u.1 * v.2.2), u.1 * v.2.1 + Z.neg (u.2.1 * v.1))
theorem k7_same_unit : energyUnit = torqueUnit := rfl
theorem k7_dot_zero_cross_not :
    Z.weigh (dot3 (i 1, i 0, i 0) (i 0, i 1, i 0)) Z.zero ∧ Z.weigh (cross (i 1, i 0, i 0) (i 0, i 1, i 0)).2.2 Z.one := by
  decide

-- K8: same rates, different cost. Multiplications: a forward pass costs 3 per × (v·v, r·v, v·r); the backward
-- route costs 1 per × for the values plus 2 per × for the seeds, once for every pin.
def muls : G → Nat
  | G.pin _ => 0
  | G.lit _ => 0
  | G.add a b => muls a + muls b
  | G.mul a b => muls a + muls b + 1
def forwardCost (pins : Nat) (e : G) : Nat := pins * (3 * muls e)
def backwardCost (e : G) : Nat := muls e + 2 * muls e
theorem k8_one_pin_same (e : G) : forwardCost 1 e = backwardCost e := by
  show 1 * ((2 + 1) * muls e) = muls e + 2 * muls e
  rw [N.one_mul, N.succ_mul, N.add_comm]
theorem k8_three_pins : forwardCost 3 G.x5 = 36 ∧ backwardCost G.x5 = 12 := by decide

-- K9: the weigh is a congruence and transitive, so a reading does not depend on which pair carries it
theorem weigh_symm {a b : Z} (h : Z.weigh a b) : Z.weigh b a := h.symm

theorem add_congr {a a' b b' : Z} (h1 : Z.weigh a a') (h2 : Z.weigh b b') : Z.weigh (a + b) (a' + b') := by
  show a.p + b.p + (a'.n + b'.n) = a'.p + b'.p + (a.n + b.n)
  rw [N.add_add_add_comm a.p b.p a'.n b'.n, h1, h2, N.add_add_add_comm a'.p a.n b'.p b.n]

theorem mul_congr_left {a a' : Z} (b : Z) (h : Z.weigh a a') : Z.weigh (a * b) (a' * b) := by
  have e1 : a.p * b.p + a'.n * b.p = a'.p * b.p + a.n * b.p := by
    rw [← N.right_distrib, ← N.right_distrib, h]
  have e2 : a'.p * b.n + a.n * b.n = a.p * b.n + a'.n * b.n := by
    rw [← N.right_distrib, ← N.right_distrib, h.symm]
  show a.p * b.p + a.n * b.n + (a'.p * b.n + a'.n * b.p) = a'.p * b.p + a'.n * b.n + (a.p * b.n + a.n * b.p)
  rw [N.add_comm (a'.p * b.n) (a'.n * b.p),
    N.add_add_add_comm (a.p * b.p) (a.n * b.n) (a'.n * b.p) (a'.p * b.n), e1,
    N.add_comm (a.n * b.n) (a'.p * b.n), e2,
    N.add_add_add_comm (a'.p * b.p) (a.n * b.p) (a.p * b.n) (a'.n * b.n),
    N.add_add_add_comm (a'.p * b.p) (a'.n * b.n) (a.p * b.n) (a.n * b.p),
    N.add_comm (a.n * b.p) (a'.n * b.n)]

theorem mul_congr {a a' b b' : Z} (h1 : Z.weigh a a') (h2 : Z.weigh b b') : Z.weigh (a * b) (a' * b') := by
  have l := mul_congr_left b h1
  have r := mul_congr_left a' h2
  rw [Z.mul_comm b a', Z.mul_comm b' a'] at r
  exact weigh_trans l r
where
  weigh_trans {x y z : Z} (h1 : Z.weigh x y) (h2 : Z.weigh y z) : Z.weigh x z := by
    apply N.add_right_cancel (x.p + z.n) (z.p + x.n) (y.p + y.n)
    have : x.p + y.n + (y.p + z.n) = y.p + x.n + (z.p + y.n) := by rw [h1, h2]
    rw [N.add_add_add_comm x.p y.n y.p z.n, N.add_comm y.n z.n,
      N.add_add_add_comm y.p x.n z.p y.n, N.add_comm y.p z.p] at this
    rw [N.add_add_add_comm x.p z.n y.p y.n, N.add_add_add_comm z.p x.n y.p y.n]
    exact this

end K
end PLC
