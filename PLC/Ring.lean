import PLC.Nat
/-! PLC.Ring: deciding Nat polynomial identities by computation, with the decision tied to a proof.

Normalising is a chosen representative promoted to "the" form: an intentional reification. So:
  - `norm` sorts monomials and combines coefficients. A normal form is a label, not the polynomial.
  - `sound` is the only exit: two expressions whose labels match have equal values, and this is proved for every
    assignment. Without `sound`, a matching label would be no evidence at all: `broken` below shows two
    expressions with different values that share a label under a normaliser that drops coefficients.
  - A failed match proves nothing either way. The order on monomials affects only whether equal things get equal
    labels (completeness), never whether a match is right (soundness): the proofs below never use the order.
  - Normal forms appear in no claim outside this file. -/
namespace PLC.Ring

inductive E where
  | atom (i : Nat)
  | lit (c : Nat)
  | add (a b : E)
  | mul (a b : E)

abbrev Mono := List Nat
abbrev Term := Nat × Mono
abbrev Poly := List Term

def dM (ρ : Nat → Nat) : Mono → Nat
  | [] => 1
  | a :: m => ρ a * dM ρ m
def dT (ρ : Nat → Nat) (t : Term) : Nat := t.1 * dM ρ t.2
def dP (ρ : Nat → Nat) : Poly → Nat
  | [] => 0
  | t :: p => dT ρ t + dP ρ p
def dE (ρ : Nat → Nat) : E → Nat
  | E.atom i => ρ i
  | E.lit c => c
  | E.add a b => dE ρ a + dE ρ b
  | E.mul a b => dE ρ a * dE ρ b

def minsert (a : Nat) : Mono → Mono
  | [] => [a]
  | b :: m => if a ≤ b then a :: b :: m else b :: minsert a m
def mmul : Mono → Mono → Mono
  | [], m => m
  | a :: m1, m2 => minsert a (mmul m1 m2)
def mlt : Mono → Mono → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: m, b :: n => Nat.blt a b || (Nat.beq a b && mlt m n)
def pinsert (t : Term) : Poly → Poly
  | [] => [t]
  | u :: p => if t.2 = u.2 then (t.1 + u.1, u.2) :: p else if mlt t.2 u.2 then t :: u :: p else u :: pinsert t p
def padd : Poly → Poly → Poly
  | [], q => q
  | t :: p, q => pinsert t (padd p q)
def tmul (t : Term) : Poly → Poly
  | [] => []
  | u :: q => pinsert (t.1 * u.1, mmul t.2 u.2) (tmul t q)
def pmul : Poly → Poly → Poly
  | [], _ => []
  | t :: p, q => padd (tmul t q) (pmul p q)
def norm : E → Poly
  | E.atom i => [(1, [i])]
  | E.lit c => if c = 0 then [] else [(c, [])]
  | E.add a b => padd (norm a) (norm b)
  | E.mul a b => pmul (norm a) (norm b)

theorem mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← N.mul_assoc, N.mul_comm a b, N.mul_assoc]
theorem add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← N.add_assoc, N.add_comm a b, N.add_assoc]
theorem mul4 (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) := by
  rw [N.mul_assoc, ← N.mul_assoc b c d, N.mul_comm b c, N.mul_assoc c b d, ← N.mul_assoc]

variable (ρ : Nat → Nat)

theorem dM_minsert (a : Nat) : ∀ m : Mono, dM ρ (minsert a m) = ρ a * dM ρ m
  | [] => rfl
  | b :: m => by
    show dM ρ (if a ≤ b then a :: b :: m else b :: minsert a m) = ρ a * (ρ b * dM ρ m)
    exact if h : a ≤ b then by rw [if_pos h]; rfl
      else by
        rw [if_neg h]
        show ρ b * dM ρ (minsert a m) = ρ a * (ρ b * dM ρ m)
        rw [dM_minsert a m, mul_left_comm]

theorem dM_mmul : ∀ m1 m2 : Mono, dM ρ (mmul m1 m2) = dM ρ m1 * dM ρ m2
  | [], m2 => (N.one_mul _).symm
  | a :: m1, m2 => by
    show dM ρ (minsert a (mmul m1 m2)) = ρ a * dM ρ m1 * dM ρ m2
    rw [dM_minsert, dM_mmul m1 m2, N.mul_assoc]

theorem dP_pinsert (t : Term) : ∀ p : Poly, dP ρ (pinsert t p) = dT ρ t + dP ρ p
  | [] => rfl
  | u :: p => by
    show dP ρ (if t.2 = u.2 then (t.1 + u.1, u.2) :: p else if mlt t.2 u.2 then t :: u :: p else u :: pinsert t p) =
      dT ρ t + (dT ρ u + dP ρ p)
    exact if h : t.2 = u.2 then by
        rw [if_pos h]
        show (t.1 + u.1) * dM ρ u.2 + dP ρ p = t.1 * dM ρ t.2 + (u.1 * dM ρ u.2 + dP ρ p)
        rw [h, N.right_distrib, N.add_assoc]
      else by
        rw [if_neg h]
        exact if h2 : mlt t.2 u.2 = true then by rw [if_pos h2]; rfl
          else by
            rw [if_neg h2]
            show dT ρ u + dP ρ (pinsert t p) = dT ρ t + (dT ρ u + dP ρ p)
            rw [dP_pinsert t p, add_left_comm]

theorem dP_padd : ∀ p q : Poly, dP ρ (padd p q) = dP ρ p + dP ρ q
  | [], q => (N.zero_add _).symm
  | t :: p, q => by
    show dP ρ (pinsert t (padd p q)) = dT ρ t + dP ρ p + dP ρ q
    rw [dP_pinsert, dP_padd p q, N.add_assoc]

theorem dP_tmul (t : Term) : ∀ q : Poly, dP ρ (tmul t q) = dT ρ t * dP ρ q
  | [] => rfl
  | u :: q => by
    show dP ρ (pinsert (t.1 * u.1, mmul t.2 u.2) (tmul t q)) = t.1 * dM ρ t.2 * (u.1 * dM ρ u.2 + dP ρ q)
    rw [dP_pinsert, dP_tmul t q, N.left_distrib]
    show t.1 * u.1 * dM ρ (mmul t.2 u.2) + dT ρ t * dP ρ q =
      t.1 * dM ρ t.2 * (u.1 * dM ρ u.2) + t.1 * dM ρ t.2 * dP ρ q
    rw [dM_mmul, mul4]
    rfl

theorem dP_pmul : ∀ p q : Poly, dP ρ (pmul p q) = dP ρ p * dP ρ q
  | [], q => (N.zero_mul _).symm
  | t :: p, q => by
    show dP ρ (padd (tmul t q) (pmul p q)) = (dT ρ t + dP ρ p) * dP ρ q
    rw [dP_padd, dP_tmul, dP_pmul p q, N.right_distrib]

theorem dP_norm : ∀ e : E, dP ρ (norm e) = dE ρ e
  | E.atom i => by
    show 1 * (ρ i * 1) + 0 = ρ i
    rw [N.add_zero, N.mul_one, N.one_mul]
  | E.lit c => by
    show dP ρ (if c = 0 then [] else [(c, [])]) = c
    exact if h : c = 0 then by rw [if_pos h, h]; rfl
      else by rw [if_neg h]; show c * 1 + 0 = c; rw [N.add_zero, N.mul_one]
  | E.add a b => by
    show dP ρ (padd (norm a) (norm b)) = dE ρ a + dE ρ b
    rw [dP_padd, dP_norm a, dP_norm b]
  | E.mul a b => by
    show dP ρ (pmul (norm a) (norm b)) = dE ρ a * dE ρ b
    rw [dP_pmul, dP_norm a, dP_norm b]

/-- the atom lookup used by the tactic, every case written: core List.getD goes through a sparse-cases match whose
termination proof costs propext, and that axiom would ride along in every proof the tactic writes. -/
def at' : List Nat → Nat → Nat
  | [], 0 => 0
  | [], _ + 1 => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => at' l n

/-- the only exit: matching labels give equal values, for every assignment -/
theorem sound (a b : E) (h : norm a = norm b) : dE ρ a = dE ρ b := by
  rw [← dP_norm ρ a, h, dP_norm]

/-- planted: a normaliser that drops coefficients. Two expressions with different values get the same label. -/
def brokenNorm (e : E) : List Mono := (norm e).map Prod.snd
theorem broken : brokenNorm (E.add (E.atom 0) (E.atom 0)) = brokenNorm (E.atom 0) ∧
    dE (fun _ => 1) (E.add (E.atom 0) (E.atom 0)) ≠ dE (fun _ => 1) (E.atom 0) := ⟨rfl, by decide⟩

end PLC.Ring
