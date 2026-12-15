import PLC.Div
import PLC.Learn
import PLCTac
import Price
/-! PLC.StmtPrice (ported 2026-12-15 from Baxter's lab StmtPrice v2.1): the Lean half of StmtPrice v2.

StmtPrice prices the step from "a checker accepted a proof" to "two statements
are the same claim": both implications proved, axioms on the equivalence
audited, distinctions billed by Price.lean's counter. v1 (../stmtprice/) priced
the doubling equivalence and refused the a*a=a plant. The torture test
(../stmtprice/TORTURE.md) found 12 kills in the Python mirror; v2's mirror
(../stmtprice2.py) restated the discipline. This file is the Lean side of that
restatement: the maxN bridge the torture test left OPEN, refusal-aware
statement forms mirroring v2's REFUSE reading, and two fresh real pairs billed.

V = PLC statements over Z / Nat / GD graphs (PLC.Z, PLC.Graph, PLC.Div, PLC.Learn).
G = proof of both implications (Iff.intro) or a named witness against them,
    plus the Price bill on every theorem.
θ = grid agreement is refused as identity; a refusal (divByStill) is a reading,
    and one-refuse splits a pair exactly as in the v2 mirror.

Sealed bars (written before the proofs, RIGOR 2):
 L1 Bridge: maxN_eq_max and minN_eq_min proved. Claim under test: the bridge
    route to max+min=a+b (own recursion + bridges) bills fewer thms than the
    core-lemma route (73 thms, [propext], torture F3) and no axioms.
    Falsifier: any bridge theorem bills an axiom, or via_bridge thms >= 73.
    Note recorded before the run: core's Nat.succ_max_succ / Nat.succ_min_succ
    themselves depend on propext (checked 2026-12-14); the succ-succ steps
    below are therefore proved from Nat.max_def/min_def + decidable case
    split, whose pieces (Nat.succ_le_succ, Nat.le_of_succ_le_succ, ite_eq_*)
    are axiom-free. If the bridges still bill propext, L1 dies as stated.
 L2 funext bridge: maxN = Nat.max bills Quot.sound (function equality is
    Quot-funded in Lean core, torture F3). Falsifier: axioms=[] (then funext
    is free here; report as found).
 L3 Refusal pair (divMul = (pin0/pin1)*pin1 vs pin0): S1c (valQ form, cut
    ¬still (env 1)) and S2c (nd form, same cut) proved, equiv_cond proved;
    S2u (nd form, no cut) proved; ¬S1u with witness env ≡ zero (valQ refuses
    there, decide-checked); ¬(S1u ↔ S2u). Falsifier: S1u provable — guarded
    by the decide witness refused (valQ env0 divMul) = true.
 L4 End-only plant: endOnly (refusal checked only at the end, on the nd
    bottom) agrees with valQ wherever valQ answers (endOnly_agrees_on_ok),
    yet answers ok on GD.hidden where valQ refuses; ¬(∀ env e, endOnly =
    valQ). Falsifier: endOnly refuses on hidden (rfl/decide guards).
 L5 Real pair R1 (PLC.Learn x5): S_fwd5 (fwd rate weighs 5x^4) and S_back5
    (back sweep weighs 5x^4) proved for every env, equiv proved; anchors at
    env=at4 recover 1280, agreeing with PLC.Learn's own decide proofs
    (two cuts, same reading). Sign anchor checked numerically before the
    component shows were trusted: rate at x=4 is 1280 = 5*4^4.
    Falsifier: a component show fails plring, or an anchor disagrees.
 L6 Real pair R2 (PLC.Div x/(x+1)): S_rate and S_back (rate weighs
    1/(x+1)^2 on the ¬still (x+1) cut, forward and backward forms) proved,
    equiv proved; ¬S_rate_uncond and ¬S_back_uncond (witness env ≡ negOf 1,
    where x+1 is still); the vacuous equivalence of the two false
    unconditional forms proved and billed — equivalence is not truth, priced.
    Sign anchors: at x=2 top weighs 1, bottom weighs 9 (rate 1/9).
    Falsifier: an unconditional form provable (decide/rfl refusal guards).
 L7 Copied maxN_add_minN (verbatim from StmtPriceTorture.lean) bills
    10 thms / 34 defs / quot 0 / axioms [] — reproduction of the torture
    bill. Falsifier: any drift (bill sensitivity to file context).

Component expansions in `show` lines were machine-generated (mimicking
PLC.Z/PLC.Graph reduction exactly) and numerically verified at concrete
points before use; each is closed by plring. Signs were derived or
anchor-checked (L5/L6), per the SIGN-SLIP self-rule.
-/
namespace PLC.StmtPrice

open PLC

/-! ## (a) The maxN bridge

maxN/minN are the torture file's own recursions, copied verbatim (L7). The
bridge prices the step between Baxter's recursion and core's max/min
definitions — the step torture F3 left OPEN. -/

def maxN : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => maxN a b + 1

def minN : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | a + 1, b + 1 => minN a b + 1

/-- verbatim from StmtPriceTorture.lean; L7 expects its bill to reproduce -/
theorem maxN_add_minN : ∀ a b : Nat, maxN a b + minN a b = a + b
  | 0, b => by
    show b + 0 = 0 + b
    rw [N.zero_add, N.add_zero]
  | a + 1, 0 => rfl
  | a + 1, b + 1 => by
    show (maxN a b + 1) + (minN a b + 1) = (a + 1) + (b + 1)
    rw [N.add_add_add_comm (maxN a b) 1 (minN a b) 1, maxN_add_minN a b,
      N.add_add_add_comm a b 1 1]

/-- the succ-succ step without core's propext-carrying Nat.succ_max_succ:
    max_def both sides, decidable split on a ≤ b (Nat.decLe, no Classical) -/
theorem max_succ_succ' (a b : Nat) : max (a + 1) (b + 1) = max a b + 1 := by
  rw [Nat.max_def, Nat.max_def]
  by_cases h : a ≤ b
  · rw [if_pos (Nat.succ_le_succ h), if_pos h]
  · rw [if_neg (fun h' => h (Nat.le_of_succ_le_succ h')), if_neg h]

theorem min_succ_succ' (a b : Nat) : min (a + 1) (b + 1) = min a b + 1 := by
  rw [Nat.min_def, Nat.min_def]
  by_cases h : a ≤ b
  · rw [if_pos (Nat.succ_le_succ h), if_pos h]
  · rw [if_neg (fun h' => h (Nat.le_of_succ_le_succ h')), if_neg h]

/-- the bridge: Baxter's recursion reads core's max at every input.
    Nat.max is the reducible alias of max, so this is the Nat.max bridge. -/
theorem maxN_eq_max : ∀ a b : Nat, maxN a b = max a b
  | 0, b => by
    show b = max 0 b
    rw [Nat.max_def, if_pos (Nat.zero_le b)]
  | a + 1, 0 => by
    show a + 1 = max (a + 1) 0
    rw [Nat.max_def, if_neg (Nat.not_succ_le_zero a)]
  | a + 1, b + 1 => by
    show maxN a b + 1 = max (a + 1) (b + 1)
    rw [max_succ_succ', maxN_eq_max a b]

theorem minN_eq_min : ∀ a b : Nat, minN a b = min a b
  | 0, b => by
    show 0 = min 0 b
    rw [Nat.min_def, if_pos (Nat.zero_le b)]
  | a + 1, 0 => by
    show 0 = min (a + 1) 0
    rw [Nat.min_def, if_neg (Nat.not_succ_le_zero a)]
  | a + 1, b + 1 => by
    show minN a b + 1 = min (a + 1) (b + 1)
    rw [min_succ_succ', minN_eq_min a b]

/-- max+min=a+b by the bridge route: own recursion, carried across.
    Torture's core-lemma route billed 73 thms + propext for this reading. -/
theorem max_add_min_via_bridge (a b : Nat) : max a b + min a b = a + b := by
  rw [← maxN_eq_max, ← minN_eq_min]
  exact maxN_add_minN a b



/-! ## (b) Refusal-aware statement forms

divMul reads (a/b)*b against a. The valQ form refuses at a still divisor
(per-node, as PLC.Div); the nd form defers the ratio and reads through.
On the ¬still cut the forms match (equiv_cond, routed through
GD.valQ_ok). Unconditionally they split: S2u holds everywhere, S1u is
refused at env ≡ zero. This mirrors the v2 mirror's REFUSE reading:
one-refuse is a splitting witness, both-refuse is agreement. -/

def divMul : GD := GD.mul (GD.div (GD.pin 0) (GD.pin 1)) (GD.pin 1)

theorem valQ_div (env : Nat → Z) (h : ¬ Z.still (env 1)) :
    GD.valQ env (GD.div (GD.pin 0) (GD.pin 1)) = .ok (env 0 * Z.one, Z.one * env 1) := by
  show (if Z.still (env 1) then (Said.divByStill : Said (Z × Z))
        else .ok (env 0 * Z.one, Z.one * env 1)) = _
  rw [if_neg h]

theorem valQ_divMul (env : Nat → Z) (h : ¬ Z.still (env 1)) :
    GD.valQ env divMul = .ok ((env 0 * Z.one) * env 1, (Z.one * env 1) * Z.one) := by
  have hd := valQ_div env h
  have hp : GD.valQ env (GD.pin 1) = .ok (env 1, Z.one) := rfl
  show (match GD.valQ env (GD.div (GD.pin 0) (GD.pin 1)), GD.valQ env (GD.pin 1) with
        | .ok x, .ok y => (Said.ok (x.1 * y.1, x.2 * y.2) : Said (Z × Z))
        | .ok _, .divByStill => .divByStill
        | .divByStill, .ok _ => .divByStill
        | .divByStill, .divByStill => .divByStill) = _
  rw [hd, hp]

/-- S1c: valQ form of "(a/b)*b reads a", on the ¬still-divisor cut -/
def S1c : Prop := ∀ env : Nat → Z, ¬ Z.still (env 1) →
  ∃ q, GD.valQ env divMul = .ok q ∧ GD.sameRatio q (env 0, Z.one)

/-- S2c: nd form of the same claim, same cut -/
def S2c : Prop := ∀ env : Nat → Z, ¬ Z.still (env 1) →
  Z.weigh (G.val env (GD.nd divMul).1 * Z.one) (env 0 * G.val env (GD.nd divMul).2)

theorem s1c : S1c := by
  intro env h
  refine ⟨_, valQ_divMul env h, ?_⟩
  have h1 : (env 0 * Z.one) * env 1 = env 0 * env 1 := by rw [Z.mul_one]
  have h2 : (Z.one * env 1) * Z.one = env 1 := by
    rw [Z.mul_one, Z.mul_comm, Z.mul_one]
  show Z.weigh (((env 0 * Z.one) * env 1) * Z.one) (env 0 * ((Z.one * env 1) * Z.one))
  rw [Z.mul_one ((env 0 * Z.one) * env 1), h1, h2]
  exact Z.weigh_refl _

theorem s2c : S2c := by
  intro env _h
  have h1 : (env 0 * Z.one) * env 1 = env 0 * env 1 := by rw [Z.mul_one]
  have h2 : (Z.one * env 1) * Z.one = env 1 := by
    rw [Z.mul_one, Z.mul_comm, Z.mul_one]
  show Z.weigh (((env 0 * Z.one) * env 1) * Z.one) (env 0 * ((Z.one * env 1) * Z.one))
  rw [Z.mul_one ((env 0 * Z.one) * env 1), h1, h2]
  exact Z.weigh_refl _

/-- the priced equivalence on the cut: valQ form ↔ nd form.
    Forward routes through GD.valQ_ok (answered value = nd pair, bottom
    anchored); backward routes through valQ_divMul. -/
theorem equiv_cond : S1c ↔ S2c := by
  constructor
  · intro h1 env h
    obtain ⟨q, hq, hsr⟩ := h1 env h
    obtain ⟨hq1, hq2, _⟩ := GD.valQ_ok env divMul q hq
    rw [← hq1, ← hq2]
    exact hsr
  · intro h2 env h
    refine ⟨_, valQ_divMul env h, ?_⟩
    exact h2 env h

/-- S1u: the valQ form with no cut declared. PLANT: false — refused at
    env ≡ zero, where the divisor pin reads still. -/
def S1u : Prop := ∀ env : Nat → Z,
  ∃ q, GD.valQ env divMul = .ok q ∧ GD.sameRatio q (env 0, Z.one)

/-- S2u: the nd form with no cut. True everywhere: the deferred ratio
    reads through the still divisor (both sides weigh 0 there). -/
def S2u : Prop := ∀ env : Nat → Z,
  Z.weigh (G.val env (GD.nd divMul).1 * Z.one) (env 0 * G.val env (GD.nd divMul).2)

theorem s2u : S2u := by
  intro env
  have h1 : (env 0 * Z.one) * env 1 = env 0 * env 1 := by rw [Z.mul_one]
  have h2 : (Z.one * env 1) * Z.one = env 1 := by
    rw [Z.mul_one, Z.mul_comm, Z.mul_one]
  show Z.weigh (((env 0 * Z.one) * env 1) * Z.one) (env 0 * ((Z.one * env 1) * Z.one))
  rw [Z.mul_one ((env 0 * Z.one) * env 1), h1, h2]
  exact Z.weigh_refl _

/-- witness: at env ≡ zero the valQ form refuses (decide-checked) -/
theorem valQ_divMul_refuses : GD.refused (GD.valQ (fun _ => Z.zero) divMul) = true := by decide

theorem not_s1u : ¬ S1u := by
  intro h
  obtain ⟨q, hq, _⟩ := h (fun _ => Z.zero)
  have hr := valQ_divMul_refuses
  cases hv : GD.valQ (fun _ => Z.zero) divMul with
  | divByStill => rw [hv] at hq; cases hq
  | ok q' => rw [hv] at hr; cases hr

/-- the unconditional equivalence is refused: the forms split exactly at
    the refusal. Witness env ≡ zero. -/
theorem not_equiv_uncond : ¬ (S1u ↔ S2u) :=
  fun h => not_s1u (h.mpr s2u)

/-- end-only refusal: check stillness only on the final nd bottom.
    This is the deferred reading PLC.Div warns against. -/
def endOnly (env : Nat → Z) (e : GD) : Said (Z × Z) :=
  if Z.still (G.val env (GD.nd e).2) then .divByStill
  else .ok (G.val env (GD.nd e).1, G.val env (GD.nd e).2)

/-- end-only agrees with valQ wherever valQ answers (valQ_ok anchors the
    bottom, so the end check passes and the pair is the same) -/
theorem endOnly_agrees_on_ok (env : Nat → Z) (e : GD) (q : Z × Z)
    (h : GD.valQ env e = .ok q) : endOnly env e = .ok q := by
  obtain ⟨hq1, hq2, hns⟩ := GD.valQ_ok env e q h
  unfold endOnly
  rw [if_neg (by rw [← hq2]; exact hns), ← hq1, ← hq2]

/-- PLANT: end-only answers on GD.hidden (1/(1/0)) where valQ refuses:
    the still lands in a numerator, the end bottom is anchored, and the
    deferred reading turns "no value" into the ratio 0/1. -/
theorem endOnly_hidden_answers : endOnly GD.two GD.hidden = .ok (Z.zero, Z.one) := by
  unfold endOnly
  rw [if_neg (by decide : ¬ Z.still (G.val GD.two (GD.nd GD.hidden).2))]
  rfl

theorem not_endonly_eq_valQ : ¬ (∀ env e, endOnly env e = GD.valQ env e) := by
  intro h
  have hh := h GD.two GD.hidden
  rw [endOnly_hidden_answers] at hh
  have hr := GD.hidden_refusal.1
  rw [← hh] at hr
  exact absurd hr (by decide)

/-! ## (c) Real pair R1: x5 rate, forward form vs backward form (PLC.Learn)

Learn.x5_rate_forward / x5_rate_backward decide the rate at env=at4.
Here both forms are stated for every env and proved: forward by stepwise
mix-weighs, backward by G.back_fwd. The equivalence stands on back_fwd. -/

theorem fwd_x2_r (env : Nat → Z) :
    Z.weigh (G.fwd env 0 (G.mul (G.pin 0) (G.pin 0))).r (Z.ofNat 2 * env 0) := by
  show Z.weigh (Z.one * env 0 + env 0 * Z.one) (Z.ofNat 2 * env 0)
  rw [Z.mul_comm Z.one (env 0), Z.mul_one]
  show (((env 0).p + (env 0).p) + ((2 * (env 0).n) + (0 * (env 0).p))) = (((2 * (env 0).p) + (0 * (env 0).n)) + ((env 0).n + (env 0).n))
  plring

theorem step3 (env : Nat → Z) :
    Z.weigh ((Z.ofNat 2 * env 0) * env 0 + (env 0 * env 0) * Z.one) (Z.ofNat 3 * (env 0 * env 0)) := by
  rw [Z.mul_assoc, Z.mul_one]
  show ((((2 * (((env 0).p * (env 0).p) + ((env 0).n * (env 0).n))) + (0 * (((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)))) + (((env 0).p * (env 0).p) + ((env 0).n * (env 0).n))) + ((3 * (((env 0).p * (env 0).n) + ((env 0).n * (env 0).p))) + (0 * (((env 0).p * (env 0).p) + ((env 0).n * (env 0).n))))) = (((3 * (((env 0).p * (env 0).p) + ((env 0).n * (env 0).n))) + (0 * (((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)))) + (((2 * (((env 0).p * (env 0).n) + ((env 0).n * (env 0).p))) + (0 * (((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)))) + (((env 0).p * (env 0).n) + ((env 0).n * (env 0).p))))
  plring

theorem fwd_x3_r (env : Nat → Z) :
    Z.weigh (G.fwd env 0 (G.mul (G.mul (G.pin 0) (G.pin 0)) (G.pin 0))).r
      (Z.ofNat 3 * (env 0 * env 0)) := by
  have hv : (G.fwd env 0 (G.mul (G.pin 0) (G.pin 0))).v = env 0 * env 0 := rfl
  have hvw : Z.weigh (G.fwd env 0 (G.mul (G.pin 0) (G.pin 0))).v (env 0 * env 0) := by
    rw [hv]
    exact Z.weigh_refl _
  show Z.weigh ((G.fwd env 0 (G.mul (G.pin 0) (G.pin 0))).r * env 0
      + (G.fwd env 0 (G.mul (G.pin 0) (G.pin 0))).v * Z.one) (Z.ofNat 3 * (env 0 * env 0))
  exact K.mul_congr.weigh_trans
    (K.add_congr (K.mul_congr (fwd_x2_r env) (Z.weigh_refl _))
      (K.mul_congr hvw (Z.weigh_refl _))) (step3 env)

theorem step4 (env : Nat → Z) :
    Z.weigh ((Z.ofNat 3 * (env 0 * env 0)) * env 0 + (env 0 * env 0 * env 0) * Z.one)
      (Z.ofNat 4 * (env 0 * env 0 * env 0)) := by
  rw [Z.mul_assoc, Z.mul_one]
  show ((((3 * (((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n))) + (0 * (((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p)))) + (((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n))) + ((4 * (((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p))) + (0 * (((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n))))) = (((4 * (((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n))) + (0 * (((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p)))) + (((3 * (((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p))) + (0 * (((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n)))) + (((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p))))
  plring

theorem fwd_x4_r (env : Nat → Z) :
    Z.weigh (G.fwd env 0 (G.mul (G.mul (G.mul (G.pin 0) (G.pin 0)) (G.pin 0)) (G.pin 0))).r
      (Z.ofNat 4 * (env 0 * env 0 * env 0)) := by
  have hv : (G.fwd env 0 (G.mul (G.mul (G.pin 0) (G.pin 0)) (G.pin 0))).v
      = env 0 * env 0 * env 0 := rfl
  have hvw : Z.weigh (G.fwd env 0 (G.mul (G.mul (G.pin 0) (G.pin 0)) (G.pin 0))).v
      (env 0 * env 0 * env 0) := by
    rw [hv]
    exact Z.weigh_refl _
  show Z.weigh ((G.fwd env 0 (G.mul (G.mul (G.pin 0) (G.pin 0)) (G.pin 0))).r * env 0
      + (G.fwd env 0 (G.mul (G.mul (G.pin 0) (G.pin 0)) (G.pin 0))).v * Z.one)
      (Z.ofNat 4 * (env 0 * env 0 * env 0))
  exact K.mul_congr.weigh_trans
    (K.add_congr (K.mul_congr (fwd_x3_r env) (Z.weigh_refl _))
      (K.mul_congr hvw (Z.weigh_refl _))) (step4 env)

theorem step5 (env : Nat → Z) :
    Z.weigh ((Z.ofNat 4 * (env 0 * env 0 * env 0)) * env 0
        + (env 0 * env 0 * env 0 * env 0) * Z.one)
      (Z.ofNat 5 * (env 0 * env 0 * env 0 * env 0)) := by
  rw [Z.mul_assoc, Z.mul_one]
  show ((((4 * (((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n)) * (env 0).p) + ((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p)) * (env 0).n))) + (0 * (((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n)) * (env 0).n) + ((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p)) * (env 0).p)))) + (((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n)) * (env 0).p) + ((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p)) * (env 0).n))) + ((5 * (((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n)) * (env 0).n) + ((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p)) * (env 0).p))) + (0 * (((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n)) * (env 0).p) + ((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p)) * (env 0).n))))) = (((5 * (((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n)) * (env 0).p) + ((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p)) * (env 0).n))) + (0 * (((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n)) * (env 0).n) + ((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p)) * (env 0).p)))) + (((4 * (((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n)) * (env 0).n) + ((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p)) * (env 0).p))) + (0 * (((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n)) * (env 0).p) + ((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p)) * (env 0).n)))) + (((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).p) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).n)) * (env 0).n) + ((((((env 0).p * (env 0).p) + ((env 0).n * (env 0).n)) * (env 0).n) + ((((env 0).p * (env 0).n) + ((env 0).n * (env 0).p)) * (env 0).p)) * (env 0).p))))
  plring

theorem fwd_x5_r (env : Nat → Z) :
    Z.weigh (G.fwd env 0 G.x5).r (Z.ofNat 5 * (env 0 * env 0 * env 0 * env 0)) := by
  have hv : (G.fwd env 0 (G.mul (G.mul (G.mul (G.pin 0) (G.pin 0)) (G.pin 0)) (G.pin 0))).v
      = env 0 * env 0 * env 0 * env 0 := rfl
  have hvw : Z.weigh (G.fwd env 0 (G.mul (G.mul (G.mul (G.pin 0) (G.pin 0)) (G.pin 0)) (G.pin 0))).v
      (env 0 * env 0 * env 0 * env 0) := by
    rw [hv]
    exact Z.weigh_refl _
  show Z.weigh ((G.fwd env 0 (G.mul (G.mul (G.mul (G.pin 0) (G.pin 0)) (G.pin 0)) (G.pin 0))).r * env 0
      + (G.fwd env 0 (G.mul (G.mul (G.mul (G.pin 0) (G.pin 0)) (G.pin 0)) (G.pin 0))).v * Z.one)
      (Z.ofNat 5 * (env 0 * env 0 * env 0 * env 0))
  exact K.mul_congr.weigh_trans
    (K.add_congr (K.mul_congr (fwd_x4_r env) (Z.weigh_refl _))
      (K.mul_congr hvw (Z.weigh_refl _))) (step5 env)

def S_fwd5 : Prop := ∀ env : Nat → Z,
  Z.weigh (G.fwd env 0 G.x5).r (Z.ofNat 5 * (env 0 * env 0 * env 0 * env 0))

def S_back5 : Prop := ∀ env : Nat → Z,
  Z.weigh (G.back env G.x5 Z.one 0) (Z.ofNat 5 * (env 0 * env 0 * env 0 * env 0))

theorem s_fwd5 : S_fwd5 := fun env => fwd_x5_r env

theorem s_back5 : S_back5 := by
  intro env
  rw [G.back_fwd]
  exact K.mul_congr.weigh_trans (GD.one_mul_weigh _) (s_fwd5 env)

/-- the priced equivalence: backward form stands on G.back_fwd + s_fwd5 -/
theorem equiv_fwd_back5 : S_fwd5 ↔ S_back5 :=
  ⟨fun _ => s_back5, fun _ => s_fwd5⟩

/-- anchors: the general theorems specialised at at4 recover Learn's
    decide-proved 1280 (two cuts, same reading) -/
theorem x5_anchor_fwd : Z.weigh (G.fwd G.at4 0 G.x5).r (Z.ofNat 1280) :=
  K.mul_congr.weigh_trans (s_fwd5 G.at4) (by decide)

theorem x5_anchor_back : Z.weigh (G.back G.at4 G.x5 Z.one 0) (Z.ofNat 1280) :=
  K.mul_congr.weigh_trans (s_back5 G.at4) (by decide)

/-! ## (c) Real pair R2: x/(x+1) rate, rateQ form vs backQ form (PLC.Div)

Div.example_rate / example_back decide the rate at env=two. Here both
forms are stated for every env on the ¬still (x+1) cut: rateQ by direct
computation (fwd/val of the nd graphs reduce to Z expressions whose
weighs are ring steps), backQ by GD.backQ_rateQ. Unconditionally both
forms are false (refusal at env ≡ negOf 1, where x+1 is still), and
their equivalence holds vacuously — billed below, because equivalence
is not truth and the price record should say so. -/

theorem still_d1 (env : Nat → Z) (h : ¬ Z.still (env 0 + Z.one)) :
    ¬ Z.still (env 0 * Z.one + Z.one * Z.one) := by
  intro hs
  apply h
  have hp : (env 0 * Z.one + Z.one * Z.one).p = (env 0).p + 1 := by
    show ((((env 0).p * 1) + ((env 0).n * 0)) + ((1 * 1) + (0 * 0))) = ((env 0).p + 1)
    plring
  have hn : (env 0 * Z.one + Z.one * Z.one).n = (env 0).n + 0 := by
    show ((((env 0).p * 0) + ((env 0).n * 1)) + ((1 * 0) + (0 * 1))) = ((env 0).n + 0)
    plring
  have hs' : (env 0 * Z.one + Z.one * Z.one).p = (env 0 * Z.one + Z.one * Z.one).n := hs
  show (env 0).p + 1 = (env 0).n + 0
  rw [← hp, ← hn]
  exact hs'

theorem valQ_xOverXp1 (env : Nat → Z) (h : ¬ Z.still (env 0 + Z.one)) :
    GD.valQ env GD.xOverXp1
      = .ok (env 0 * (Z.one * Z.one), Z.one * (env 0 * Z.one + Z.one * Z.one)) := by
  show (if Z.still (env 0 * Z.one + Z.one * Z.one) then (Said.divByStill : Said (Z × Z))
        else .ok (env 0 * (Z.one * Z.one), Z.one * (env 0 * Z.one + Z.one * Z.one))) = _
  rw [if_neg (still_d1 env h)]

theorem rateQ_xOverXp1 (env : Nat → Z) (h : ¬ Z.still (env 0 + Z.one)) :
    GD.rateQ env 0 GD.xOverXp1
      = .ok ((G.fwd env 0 (GD.nd GD.xOverXp1).1).r * G.val env (GD.nd GD.xOverXp1).2
          + Z.neg (G.val env (GD.nd GD.xOverXp1).1 * (G.fwd env 0 (GD.nd GD.xOverXp1).2).r),
        G.val env (GD.nd GD.xOverXp1).2 * G.val env (GD.nd GD.xOverXp1).2) := by
  unfold GD.rateQ
  rw [valQ_xOverXp1 env h]

def S_rate : Prop := ∀ env : Nat → Z, ¬ Z.still (env 0 + Z.one) →
  ∃ q, GD.rateQ env 0 GD.xOverXp1 = .ok q
    ∧ GD.sameRatio q (Z.one, (env 0 + Z.one) * (env 0 + Z.one))

def S_back : Prop := ∀ env : Nat → Z, ¬ Z.still (env 0 + Z.one) →
  ∃ q, GD.backQ env 0 GD.xOverXp1 = .ok q
    ∧ GD.sameRatio q (Z.one, (env 0 + Z.one) * (env 0 + Z.one))

theorem s_rate : S_rate := by
  intro env h
  have e1 : (G.fwd env 0 (GD.nd GD.xOverXp1).1).r = Z.one := by
    show Z.one * Z.one + env 0 * Z.zero = Z.one
    rw [Z.mul_zero, Z.mul_one]
    rfl
  have e2 : G.val env (GD.nd GD.xOverXp1).2 = env 0 + Z.one := by
    show Z.one * (env 0 * Z.one + Z.one * Z.one) = env 0 + Z.one
    rw [Z.mul_one, show Z.one * Z.one = Z.one from rfl,
      Z.mul_comm Z.one (env 0 + Z.one), Z.mul_one]
  have e3 : G.val env (GD.nd GD.xOverXp1).1 = env 0 := by
    show env 0 * (Z.one * Z.one) = env 0
    rw [show Z.one * Z.one = Z.one from rfl, Z.mul_one]
  have e4 : (G.fwd env 0 (GD.nd GD.xOverXp1).2).r = Z.one := by
    show Z.zero * (env 0 * Z.one + Z.one * Z.one)
        + Z.one * ((Z.one * Z.one + env 0 * Z.zero) + (Z.zero * Z.one + Z.one * Z.zero)) = Z.one
    rw [show Z.zero * Z.one + Z.one * Z.zero = Z.zero from rfl, Z.mul_zero,
      show Z.one * Z.one = Z.one from rfl, Z.mul_one,
      Z.mul_comm Z.zero (env 0 + Z.one), Z.mul_zero]
    rfl
  have htop : Z.weigh (Z.one * (env 0 + Z.one) + Z.neg (env 0 * Z.one)) Z.one := by
    rw [Z.mul_comm Z.one (env 0 + Z.one), Z.mul_one, Z.mul_one, Z.add_assoc,
      Z.add_comm Z.one (Z.neg (env 0)), ← Z.add_assoc]
    exact K.add_congr (Z.add_neg (env 0)) (Z.weigh_refl _)
  refine ⟨_, rateQ_xOverXp1 env h, ?_⟩
  rw [e1, e2, e3, e4]
  show Z.weigh ((Z.one * (env 0 + Z.one) + Z.neg (env 0 * Z.one))
      * ((env 0 + Z.one) * (env 0 + Z.one)))
    (Z.one * ((env 0 + Z.one) * (env 0 + Z.one)))
  exact K.mul_congr htop (Z.weigh_refl _)

theorem s_back : S_back := by
  intro env h
  obtain ⟨q, hq, hsr⟩ := s_rate env h
  obtain ⟨t, b⟩ := q
  obtain ⟨t', ht', hweigh⟩ := (GD.backQ_rateQ env 0 GD.xOverXp1).1 t b hq
  refine ⟨(t', b), ht', ?_⟩
  exact K.mul_congr.weigh_trans (K.mul_congr hweigh (Z.weigh_refl _)) hsr

/-- the priced equivalence: backQ form stands on s_rate + GD.backQ_rateQ -/
theorem equiv_rate_back : S_rate ↔ S_back :=
  ⟨fun _ => s_back, fun _ => s_rate⟩

def S_rate_uncond : Prop := ∀ env : Nat → Z,
  ∃ q, GD.rateQ env 0 GD.xOverXp1 = .ok q
    ∧ GD.sameRatio q (Z.one, (env 0 + Z.one) * (env 0 + Z.one))

def S_back_uncond : Prop := ∀ env : Nat → Z,
  ∃ q, GD.backQ env 0 GD.xOverXp1 = .ok q
    ∧ GD.sameRatio q (Z.one, (env 0 + Z.one) * (env 0 + Z.one))

/-- witness: at env ≡ negOf 1, x+1 is still (⟨1,1⟩) and valQ refuses -/
theorem valQ_neg_one : GD.valQ (fun _ => Z.negOf 1) GD.xOverXp1 = .divByStill := by
  show (if Z.still (Z.negOf 1 * Z.one + Z.one * Z.one) then (Said.divByStill : Said (Z × Z))
        else .ok (Z.negOf 1 * (Z.one * Z.one), Z.one * (Z.negOf 1 * Z.one + Z.one * Z.one))) = _
  rw [if_pos (by decide)]

theorem rateQ_neg_one : GD.rateQ (fun _ => Z.negOf 1) 0 GD.xOverXp1 = .divByStill := by
  unfold GD.rateQ
  rw [valQ_neg_one]

theorem backQ_neg_one : GD.backQ (fun _ => Z.negOf 1) 0 GD.xOverXp1 = .divByStill := by
  unfold GD.backQ
  rw [valQ_neg_one]

theorem not_s_rate_uncond : ¬ S_rate_uncond := by
  intro h
  obtain ⟨q, hq, _⟩ := h (fun _ => Z.negOf 1)
  rw [rateQ_neg_one] at hq
  cases hq

theorem not_s_back_uncond : ¬ S_back_uncond := by
  intro h
  obtain ⟨q, hq, _⟩ := h (fun _ => Z.negOf 1)
  rw [backQ_neg_one] at hq
  cases hq

/-- PLANT (honest): the two unconditional forms match — vacuously,
    both being false. Equivalence is not truth; the bill below prices a
    step that buys nothing, and the record says so. -/
theorem equiv_uncond_vacuous : S_rate_uncond ↔ S_back_uncond :=
  ⟨fun h => absurd h not_s_rate_uncond, fun h => absurd h not_s_back_uncond⟩

end PLC.StmtPrice

open Lean Elab Command in
elab "#bill " t:ident : command => do
  let env ← getEnv
  let b := bill env t.getId
  let ax ← Lean.collectAxioms t.getId
  logInfo m!"BILL {t.getId} axioms=[{String.intercalate "," (ax.toList.map toString)}] ctors={b.ctors} types={b.types} defs={b.defs} thms={b.thms} recs={b.recs} quot={b.quots}"

#print axioms PLC.StmtPrice.max_add_min_via_bridge
#print axioms PLC.StmtPrice.equiv_cond
#print axioms PLC.StmtPrice.equiv_fwd_back5
#print axioms PLC.StmtPrice.equiv_rate_back
#bill PLC.StmtPrice.maxN_add_minN
#bill PLC.StmtPrice.max_succ_succ'
#bill PLC.StmtPrice.min_succ_succ'
#bill PLC.StmtPrice.maxN_eq_max
#bill PLC.StmtPrice.minN_eq_min
#bill PLC.StmtPrice.max_add_min_via_bridge
#bill PLC.StmtPrice.valQ_divMul
#bill PLC.StmtPrice.s1c
#bill PLC.StmtPrice.s2c
#bill PLC.StmtPrice.equiv_cond
#bill PLC.StmtPrice.s2u
#bill PLC.StmtPrice.not_s1u
#bill PLC.StmtPrice.not_equiv_uncond
#bill PLC.StmtPrice.endOnly_agrees_on_ok
#bill PLC.StmtPrice.endOnly_hidden_answers
#bill PLC.StmtPrice.not_endonly_eq_valQ
#bill PLC.StmtPrice.fwd_x2_r
#bill PLC.StmtPrice.fwd_x5_r
#bill PLC.StmtPrice.s_fwd5
#bill PLC.StmtPrice.s_back5
#bill PLC.StmtPrice.equiv_fwd_back5
#bill PLC.StmtPrice.x5_anchor_fwd
#bill PLC.StmtPrice.x5_anchor_back
#bill PLC.StmtPrice.s_rate
#bill PLC.StmtPrice.s_back
#bill PLC.StmtPrice.equiv_rate_back
#bill PLC.StmtPrice.not_s_rate_uncond
#bill PLC.StmtPrice.not_s_back_uncond
#bill PLC.StmtPrice.equiv_uncond_vacuous
#bill PLC.GD.backQ_rateQ
#bill PLC.GD.example_rate
#bill PLC.GD.example_back
#bill PLC.G.x5_rate_forward
#bill PLC.G.x5_rate_backward
