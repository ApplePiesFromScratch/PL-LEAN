import PLC.Div
/-! PLC.Bridge: the bridge move, described mechanically (rigor docs/BRIDGES.md).

A crossing is two readings of the same input, a toll, and a proof that the readings agree where the toll is paid
(`Crossing`). Nothing more is carried: at an input where the readings differ, the toll is unpaid (`unpaid`), so a
statement with the toll dropped, that the readings agree everywhere, fails at that input (`no_free_crossing`).

The instance here is division. Cut A refuses at every division node (`GD.valQ`). Cut B forms the division-free
numerator and denominator graphs and refuses only if the final denominator is still (`cutB`). Where cut A answers,
cut B gives the same pair (`crossing`); the toll is that cut A answered, and `division` packs the two cuts, the toll
and its proof. Cut B has a test of its own, an anchored final denominator; put in the toll's place, the statement
fails (`toll_dropped`), and `GD.hidden`, 1/(1/0), is the input where it fails (`witness_differs`).

Total division pays the toll by stipulation: a refusal is read as the pair (0, 0) (`stipulated`). Under the
cross-multiplied test of two ratios, that pair reads the same ratio as every pair (`stipulated_any`); the crossing
goes through because the reading it lands on tells nothing apart. -/
namespace PLC
namespace Bridge
open GD

/-- a crossing: two readings, a toll, and agreement where the toll is paid -/
structure Crossing (X Y : Type) where
  a : X → Y
  b : X → Y
  toll : X → Prop
  pays : ∀ x, toll x → a x = b x

/-- where the readings differ, the toll is unpaid -/
theorem unpaid {X Y : Type} (c : Crossing X Y) (x : X) (d : c.a x ≠ c.b x) : ¬ c.toll x :=
  fun t => d (c.pays x t)

/-- and the toll-free statement fails there -/
theorem no_free_crossing {X Y : Type} (c : Crossing X Y) (x : X) (d : c.a x ≠ c.b x) : ¬ ∀ y, c.a y = c.b y :=
  fun h => d (h x)

/-- cut B: the deferred ratio, refusing only when the final denominator is still -/
def cutB (env : Nat → Z) (e : GD) : Said (Z × Z) :=
  if Z.still (G.val env (nd e).2) then .divByStill else .ok (G.val env (nd e).1, G.val env (nd e).2)

/-- the bridge, with its toll: where cut A answers, cut B gives the same pair -/
theorem crossing (env : Nat → Z) (e : GD) (q : Z × Z) (h : valQ env e = .ok q) : cutB env e = .ok q := by
  have k := valQ_ok env e q h
  show (if Z.still (G.val env (nd e).2) then _ else _) = _
  rw [← k.2.1, if_neg k.2.2, ← k.1]

/-- the toll paid, the two readings agree -/
theorem pays (env : Nat → Z) (e : GD) (t : refused (valQ env e) = false) : valQ env e = cutB env e := by
  cases hv : valQ env e with
  | ok q => exact (crossing env e q hv).symm
  | divByStill => rw [hv] at t; exact Bool.noConfusion t

/-- the division crossing: cut A, cut B, the toll (cut A answered), and its proof -/
def division : Crossing ((Nat → Z) × GD) (Said (Z × Z)) where
  a x := valQ x.1 x.2
  b x := cutB x.1 x.2
  toll x := refused (valQ x.1 x.2) = false
  pays x t := pays x.1 x.2 t

/-- at 1/(1/0) cut A refuses and cut B answers -/
theorem witness : refused (valQ two hidden) = true ∧ refused (cutB two hidden) = false := by decide

theorem witness_differs : division.a (two, hidden) ≠ division.b (two, hidden) := fun h => by
  have w := witness
  have k : refused (valQ two hidden) = refused (cutB two hidden) := congrArg refused h
  rw [w.1, w.2] at k
  exact Bool.noConfusion k

/-- cut B's own test, an anchored final denominator, put in the toll's place: the statement fails -/
theorem toll_dropped :
    ¬ ∀ (env : Nat → Z) (e : GD), ¬ Z.still (G.val env (nd e).2) → refused (valQ env e) = false :=
  fun h => Bool.noConfusion ((h two hidden hidden_refusal.2.1).symm.trans hidden_refusal.1)

/-- total division: the refusal read as (0, 0) -/
theorem stipulated : okOr (valQ two hidden) = (Z.zero, Z.zero) := rfl

/-- and (0, 0) reads the same ratio as every pair -/
theorem stipulated_any (y : Z × Z) : sameRatio (Z.zero, Z.zero) y := by
  show Z.weigh (Z.zero * y.2) (y.1 * Z.zero)
  rw [Z.zero_mul, Z.mul_zero]
  exact Z.weigh_refl _

end Bridge
end PLC
