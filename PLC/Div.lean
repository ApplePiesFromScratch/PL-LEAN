import PLC.Tape
import PLC.ZDiv
import PLC.Conflate
/-! PLC.Div: division in graphs, by the rule that a ratio is formed only between two readings.

Inside the graph nothing divides. Each node carries two division-free graphs, a numerator and a denominator (`nd`);
a division swaps channels: (a/b) = (Na·Db) over (Da·Nb). The one real ratio is read at the end.

Refusals are checked at every division node (`valQ`, every case written: a wildcard over constructors costs propext): a divisor whose value is still (gain = loss) is theta there.
Checking only at the end is not enough: in a/(b/0) the zero lands in a numerator, the final denominator is anchored,
and the deferred ratio reads 0 where the graph has no value (`hidden_refusal`). Deferring the ratio is safe only
together with the per-node check.

Rates: the rate of the quotient is read once from the readings of N and D: (N'·D − N·D') over D·D. Backward: one
stored-value sweep over N and one over D (Tape), proved to weigh the same top and bottom. -/
namespace PLC

inductive Said (α : Type) where
  | ok (a : α)
  | divByStill        -- a divisor's value is still: no anchor at that node

inductive GD where
  | pin (j : Nat)
  | lit (c : Z)
  | add (a b : GD)
  | mul (a b : GD)
  | div (a b : GD)

namespace GD

/-- the numerator and denominator graphs: nothing divides -/
def nd : GD → G × G
  | pin j => (G.pin j, G.lit Z.one)
  | lit c => (G.lit c, G.lit Z.one)
  | add a b =>
    let x := nd a
    let y := nd b
    (G.add (G.mul x.1 y.2) (G.mul y.1 x.2), G.mul x.2 y.2)
  | mul a b =>
    let x := nd a
    let y := nd b
    (G.mul x.1 y.1, G.mul x.2 y.2)
  | div a b =>
    let x := nd a
    let y := nd b
    (G.mul x.1 y.2, G.mul x.2 y.1)

/-- values as unreduced (top, bottom) pairs, refusing at every division node whose divisor is still -/
def valQ (env : Nat → Z) : GD → Said (Z × Z)
  | pin j => .ok (env j, Z.one)
  | lit c => .ok (c, Z.one)
  | add a b =>
    match valQ env a, valQ env b with
    | .ok x, .ok y => .ok (x.1 * y.2 + y.1 * x.2, x.2 * y.2)
    | .ok _, .divByStill => .divByStill
    | .divByStill, .ok _ => .divByStill
    | .divByStill, .divByStill => .divByStill
  | mul a b =>
    match valQ env a, valQ env b with
    | .ok x, .ok y => .ok (x.1 * y.1, x.2 * y.2)
    | .ok _, .divByStill => .divByStill
    | .divByStill, .ok _ => .divByStill
    | .divByStill, .divByStill => .divByStill
  | div a b =>
    match valQ env a, valQ env b with
    | .ok x, .ok y => if Z.still y.1 then .divByStill else .ok (x.1 * y.2, x.2 * y.1)
    | .ok _, .divByStill => .divByStill
    | .divByStill, .ok _ => .divByStill
    | .divByStill, .divByStill => .divByStill

/-- an answered value is exactly the pair of N and D values, and its bottom is anchored -/
theorem valQ_ok (env : Nat → Z) : ∀ (e : GD) (q : Z × Z), valQ env e = .ok q →
    q.1 = G.val env (nd e).1 ∧ q.2 = G.val env (nd e).2 ∧ ¬ Z.still q.2
  | pin j, q, h => by
    cases h
    exact ⟨rfl, rfl, fun e => Nat.noConfusion e⟩
  | lit c, q, h => by
    cases h
    exact ⟨rfl, rfl, fun e => Nat.noConfusion e⟩
  | add a b, q, h => by
    unfold valQ at h
    revert h
    cases ha : valQ env a with
    | divByStill => cases valQ env b <;> intro h <;> cases h
    | ok x =>
      cases hb : valQ env b with
      | divByStill => intro h; cases h
      | ok y =>
        intro h
        cases h
        obtain ⟨x1, x2, x3⟩ := valQ_ok env a x ha
        obtain ⟨y1, y2, y3⟩ := valQ_ok env b y hb
        refine ⟨?_, ?_, Z.no_zero_div x3 y3⟩
        · show x.1 * y.2 + y.1 * x.2 = G.val env (nd a).1 * G.val env (nd b).2 + G.val env (nd b).1 * G.val env (nd a).2
          rw [x1, x2, y1, y2]
        · show x.2 * y.2 = G.val env (nd a).2 * G.val env (nd b).2
          rw [x2, y2]
  | mul a b, q, h => by
    unfold valQ at h
    revert h
    cases ha : valQ env a with
    | divByStill => cases valQ env b <;> intro h <;> cases h
    | ok x =>
      cases hb : valQ env b with
      | divByStill => intro h; cases h
      | ok y =>
        intro h
        cases h
        obtain ⟨x1, x2, x3⟩ := valQ_ok env a x ha
        obtain ⟨y1, y2, y3⟩ := valQ_ok env b y hb
        refine ⟨?_, ?_, Z.no_zero_div x3 y3⟩
        · show x.1 * y.1 = G.val env (nd a).1 * G.val env (nd b).1
          rw [x1, y1]
        · show x.2 * y.2 = G.val env (nd a).2 * G.val env (nd b).2
          rw [x2, y2]
  | div a b, q, h => by
    unfold valQ at h
    revert h
    cases ha : valQ env a with
    | divByStill => cases valQ env b <;> intro h <;> cases h
    | ok x =>
      cases hb : valQ env b with
      | divByStill => intro h; cases h
      | ok y =>
        intro h
        change (if Z.still y.1 then (Said.divByStill : Said (Z × Z)) else Said.ok (x.1 * y.2, x.2 * y.1)) = Said.ok q at h
        exact if hs : Z.still y.1 then by rw [if_pos hs] at h; cases h
          else by
            rw [if_neg hs] at h
            cases h
            obtain ⟨x1, x2, x3⟩ := valQ_ok env a x ha
            obtain ⟨y1, y2, _⟩ := valQ_ok env b y hb
            refine ⟨?_, ?_, Z.no_zero_div x3 hs⟩
            · show x.1 * y.2 = G.val env (nd a).1 * G.val env (nd b).2
              rw [x1, y2]
            · show x.2 * y.1 = G.val env (nd a).2 * G.val env (nd b).1
              rw [x2, y1]

/-- the rate of the quotient against pin i, read once: (N'·D − N·D') over D·D; theta if any divisor was still -/
def rateQ (env : Nat → Z) (i : Nat) (e : GD) : Said (Z × Z) :=
  match valQ env e with
  | .divByStill => .divByStill
  | .ok _ =>
    let N := (nd e).1
    let D := (nd e).2
    .ok ((G.fwd env i N).r * G.val env D + Z.neg (G.val env N * (G.fwd env i D).r), G.val env D * G.val env D)

/-- the same, with the rates of N and D taken by one stored-value backward sweep each -/
def backQ (env : Nat → Z) (i : Nat) (e : GD) : Said (Z × Z) :=
  match valQ env e with
  | .divByStill => .divByStill
  | .ok _ =>
    let N := (nd e).1
    let D := (nd e).2
    let bN := VG.backV (G.annotV env N).1 Z.one (fun _ => Z.zero) i
    let bD := VG.backV (G.annotV env D).1 Z.one (fun _ => Z.zero) i
    .ok (bN * G.val env D + Z.neg (G.val env N * bD), G.val env D * G.val env D)

theorem neg_congr {a b : Z} (h : Z.weigh a b) : Z.weigh (Z.neg a) (Z.neg b) := by
  show a.n + b.p = b.n + a.p
  rw [N.add_comm a.n b.p, N.add_comm b.n a.p]
  exact h.symm

theorem one_mul_weigh (a : Z) : Z.weigh (Z.one * a) a := by
  show 1 * a.p + 0 * a.n + a.n = a.p + (1 * a.n + 0 * a.p)
  plring

/-- backward and forward give the same top (up to the weigh) and the same bottom, and refuse together -/
theorem backQ_rateQ (env : Nat → Z) (i : Nat) (e : GD) :
    (∀ t b, rateQ env i e = .ok (t, b) → ∃ t', backQ env i e = .ok (t', b) ∧ Z.weigh t' t) ∧
    (rateQ env i e = .divByStill → backQ env i e = .divByStill) := by
  unfold rateQ backQ
  cases hv : valQ env e with
  | divByStill => exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | ok q =>
    refine ⟨fun t b h => ?_, fun h => by cases h⟩
    cases h
    refine ⟨_, rfl, ?_⟩
    have hN := K.mul_congr.weigh_trans (G.tape_sweep env (nd e).1 Z.one i) (one_mul_weigh _)
    have hD := K.mul_congr.weigh_trans (G.tape_sweep env (nd e).2 Z.one i) (one_mul_weigh _)
    exact K.add_congr (K.mul_congr hN (Z.weigh_refl _)) (neg_congr (K.mul_congr (Z.weigh_refl _) hD))

-- x/(x+1) at x = 2: value 2/3, rate 1/(x+1)² = 1/9
def xOverXp1 : GD := div (pin 0) (add (pin 0) (lit Z.one))
def two : Nat → Z := fun _ => Z.ofNat 2

/-- two pairs read the same ratio: t₁·b₂ weighs t₂·b₁ -/
def sameRatio (x y : Z × Z) : Prop := Z.weigh (x.1 * y.2) (y.1 * x.2)
instance (x y : Z × Z) : Decidable (sameRatio x y) := Nat.decEq _ _

def okOr (s : Said (Z × Z)) : Z × Z := match s with | .ok q => q | .divByStill => (Z.zero, Z.zero)

theorem example_value : sameRatio (okOr (valQ two xOverXp1)) (Z.ofNat 2, Z.ofNat 3) := by decide
theorem example_rate : sameRatio (okOr (rateQ two 0 xOverXp1)) (Z.one, Z.ofNat 9) := by decide
theorem example_back : sameRatio (okOr (backQ two 0 xOverXp1)) (Z.one, Z.ofNat 9) := by decide

/-- K12, the hidden refusal: in 1/(1/0) the per-node check refuses, while the deferred ratio alone has an anchored
bottom and reads 0. Checking only at the end would turn "no value" into 0. -/
def hidden : GD := div (lit Z.one) (div (lit Z.one) (lit Z.zero))
def refused : Said (Z × Z) → Bool
  | .divByStill => true
  | .ok _ => false
theorem hidden_refusal :
    refused (valQ two hidden) = true ∧ ¬ Z.still (G.val two (nd hidden).2) ∧ Z.still (G.val two (nd hidden).1) := by
  decide

end GD
end PLC
