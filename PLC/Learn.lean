import PLC.Graph
/-! PLC.Learn: one backward sweep fills every pin (an accumulator), and worked runs: x⁵ at 4, and one learning step
on a squared error, kept as cross-multiplied equations (no division). -/
namespace PLC
namespace Z
theorem add_zero (a : Z) : a + zero = a := rfl
instance (a b : Z) : Decidable (weigh a b) := Nat.decEq _ _
end Z

namespace G

/-- one sweep: the accumulator gains the seed at each pin it reaches -/
def backAcc (env : Nat → Z) : G → Z → (Nat → Z) → (Nat → Z)
  | pin j, s, acc => fun k => if j = k then acc k + s else acc k
  | lit _, _, acc => acc
  | add a b, s, acc => backAcc env b s (backAcc env a s acc)
  | mul a b, s, acc => backAcc env b (s * val env a) (backAcc env a (s * val env b) acc)

theorem backAcc_back (env : Nat → Z) : ∀ (e : G) (s : Z) (acc : Nat → Z) (i : Nat),
    backAcc env e s acc i = acc i + back env e s i
  | pin j, s, acc, i => by
    show (if j = i then acc i + s else acc i) = acc i + (if j = i then s else Z.zero)
    exact if h : j = i then by rw [if_pos h, if_pos h] else by rw [if_neg h, if_neg h, Z.add_zero]
  | lit _, _, acc, i => (Z.add_zero (acc i)).symm
  | add a b, s, acc, i => by
    show backAcc env b s (backAcc env a s acc) i = acc i + (back env a s i + back env b s i)
    rw [backAcc_back env b, backAcc_back env a, Z.add_assoc]
  | mul a b, s, acc, i => by
    show backAcc env b (s * val env a) (backAcc env a (s * val env b) acc) i =
      acc i + (back env a (s * val env b) i + back env b (s * val env a) i)
    rw [backAcc_back env b, backAcc_back env a, Z.add_assoc]

/-- the whole chain: one sweep from a zero accumulator gives seed × forward rate at every pin -/
theorem sweep (env : Nat → Z) (e : G) (s : Z) (i : Nat) :
    Z.weigh (backAcc env e s (fun _ => Z.zero) i) (s * (fwd env i e).r) := by
  rw [backAcc_back, back_fwd]
  show (0 : Nat) + (s * (fwd env i e).r).p + (s * (fwd env i e).r).n =
    (s * (fwd env i e).r).p + ((0 : Nat) + (s * (fwd env i e).r).n)
  rw [N.zero_add, N.zero_add]

-- x⁵ at 4: value 1024, rate 1280, both ways
def x5 : G := mul (mul (mul (mul (pin 0) (pin 0)) (pin 0)) (pin 0)) (pin 0)
def at4 : Nat → Z := fun _ => Z.ofNat 4
theorem x5_value : Z.weigh (val at4 x5) (Z.ofNat 1024) := by decide
theorem x5_rate_forward : Z.weigh (fwd at4 0 x5).r (Z.ofNat 1280) := by decide
theorem x5_rate_backward : Z.weigh (back at4 x5 Z.one 0) (Z.ofNat 1280) := by decide

/-- squared error of w·x against y: (w x − y)(w x − y); pin 0 is w, pin 1 is x -/
def sqErr (y : Nat) : G :=
  let d := add (mul (pin 0) (pin 1)) (lit (Z.negOf y))
  mul d d

def w1x3 : Nat → Z := fun k => if k = 0 then Z.ofNat 1 else Z.ofNat 3
def w2x3 : Nat → Z := fun k => if k = 0 then Z.ofNat 2 else Z.ofNat 3

theorem err_at_w1 : Z.weigh (val w1x3 (sqErr 6)) (Z.ofNat 9) := by decide
/-- the backward pass gives the rate of the error against w: −18 -/
theorem rate_at_w1 : Z.weigh (back w1x3 (sqErr 6) Z.one 0) (Z.negOf 18) := by decide
/-- one step with the anchored ratio 1/18: 18·w' = 18·w − 1·(−18), so w' = 2 -/
theorem step : Z.weigh (Z.ofNat 18 * Z.ofNat 2) (Z.ofNat 18 * Z.ofNat 1 + Z.neg (back w1x3 (sqErr 6) Z.one 0)) := by
  decide
theorem err_at_w2 : Z.weigh (val w2x3 (sqErr 6)) Z.zero := by decide

end G
end PLC
