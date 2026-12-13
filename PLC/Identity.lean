import PLC.Graph
import PLC.Conflate
/-! PLC.Identity: agreement of outputs, kept apart from identity of procedures (rigor docs/RIGOR.md rule 10).

Two graphs built from different moves, `x + x` and `2 × x`, give the same reading for every assignment of the pins and
every pin: `agree_everywhere`. They are still two graphs: `distinct`. Taking the step from the first to the claim that
the two procedures are one, `(fun env i => fwd env i doubled) = (fun env i => fwd env i scaled)`, needs `funext`, which
Lean derives from `Quot.sound`; the gate refuses it here, and `Plants/Identity.lean` takes the step so the audit shows
its price.

Identity read as stable output under perturbation, an early form of the framework's own, takes the two as one:
every perturbation of the pins gives the same reading. With the loaded history in the signature, the record of
moves each graph is built from, they differ (`history_tells`).

The nudge (0; 1), a reading still in value and moving in rate, mixed with itself reads (0; 0): `nudge_mix_self`. Dual
numbers are given an ε with ε² = 0 and derive their product from it. In the calculus mix is given, one of the three moves; this file defines it on pairs of signed
counts (`R.mix`), and the nudge is one reading
among the others; the property has a reading as an output, and the order of derivation is where the two differ. -/
namespace PLC
namespace Identity

/-- the nudge: still in value, moving in rate -/
def nudge : R := ⟨Z.zero, Z.one⟩

theorem nudge_mix_self : R.mix nudge nudge = ⟨Z.zero, Z.zero⟩ := rfl

def two : Z := ⟨2, 0⟩
def doubled : G := G.add (G.pin 0) (G.pin 0)
def scaled : G := G.mul (G.lit two) (G.pin 0)

theorem two_mul_z (a : Z) : two * a = a + a := by
  show Z.mk ((1 + 1) * a.p + 0 * a.n) ((1 + 1) * a.n + 0 * a.p) = Z.mk (a.p + a.p) (a.n + a.n)
  rw [N.zero_mul, N.zero_mul, N.succ_mul 1 a.p, N.succ_mul 1 a.n, N.one_mul, N.one_mul, N.add_zero, N.add_zero]

theorem zero_add_z (a : Z) : Z.zero + a = a := by
  show Z.mk (0 + a.p) (0 + a.n) = a
  rw [N.zero_add, N.zero_add]

theorem double_scale (x d : Z) : R.add ⟨x, d⟩ ⟨x, d⟩ = R.mix ⟨two, Z.zero⟩ ⟨x, d⟩ := by
  show R.mk (x + x) (d + d) = R.mk (two * x) (Z.zero * x + two * d)
  rw [two_mul_z, two_mul_z, Z.zero_mul, zero_add_z]

/-- the same reading for every assignment and every pin -/
theorem agree_everywhere (env : Nat → Z) (i : Nat) : G.fwd env i doubled = G.fwd env i scaled :=
  double_scale (env 0) _

/-- and still two graphs -/
theorem distinct : doubled ≠ scaled := fun h => G.noConfusion h

/-- the record of moves a graph is built from: its loaded history, counted as mixes -/
def moves : G → Nat
  | .pin _ => 0
  | .lit _ => 0
  | .add a b => moves a + moves b
  | .mul a b => moves a + moves b + 1

/-- identity read as stable output under perturbation of the inputs would make the two one (`agree_everywhere`);
the record of moves tells them apart -/
theorem history_tells : moves doubled ≠ moves scaled := fun h => Nat.noConfusion h

end Identity
end PLC
