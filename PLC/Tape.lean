import PLC.Learn
/-! PLC.Tape: a backward pass that is cost-faithful. `G.back` gives the right rates but recomputes values at every
× and runs once per pin. Here the values are computed once, stored on the
tree, and one sweep over the stored tree fills every pin. Proved equal to `backAcc`, hence to seed × forward rate. -/
namespace PLC

inductive VG where
  | pin (j : Nat)
  | lit
  | add (a b : VG)
  | mul (a b : VG) (va vb : Z)

namespace G
/-- one forward walk: the stored tree and the value -/
def annotV (env : Nat → Z) : G → VG × Z
  | pin j => (VG.pin j, env j)
  | lit c => (VG.lit, c)
  | add a b =>
    let ra := annotV env a
    let rb := annotV env b
    (VG.add ra.1 rb.1, ra.2 + rb.2)
  | mul a b =>
    let ra := annotV env a
    let rb := annotV env b
    (VG.mul ra.1 rb.1 ra.2 rb.2, ra.2 * rb.2)

theorem annotV_val (env : Nat → Z) : ∀ e : G, (annotV env e).2 = val env e
  | pin _ => rfl
  | lit _ => rfl
  | add a b => by
    show (annotV env a).2 + (annotV env b).2 = val env a + val env b
    rw [annotV_val env a, annotV_val env b]
  | mul a b => by
    show (annotV env a).2 * (annotV env b).2 = val env a * val env b
    rw [annotV_val env a, annotV_val env b]
end G

namespace VG
/-- one sweep over the stored tree: no value is recomputed -/
def backV : VG → Z → (Nat → Z) → (Nat → Z)
  | pin j, s, acc => fun k => if j = k then acc k + s else acc k
  | lit, _, acc => acc
  | add a b, s, acc => backV b s (backV a s acc)
  | mul a b va vb, s, acc => backV b (s * va) (backV a (s * vb) acc)
end VG

namespace G
theorem backV_annot (env : Nat → Z) : ∀ (e : G) (s : Z) (acc : Nat → Z),
    VG.backV (annotV env e).1 s acc = backAcc env e s acc
  | pin _, _, _ => rfl
  | lit _, _, _ => rfl
  | add a b, s, acc => by
    show VG.backV (annotV env b).1 s (VG.backV (annotV env a).1 s acc) = backAcc env b s (backAcc env a s acc)
    rw [backV_annot env a, backV_annot env b]
  | mul a b, s, acc => by
    show VG.backV (annotV env b).1 (s * (annotV env a).2) (VG.backV (annotV env a).1 (s * (annotV env b).2) acc) =
      backAcc env b (s * val env a) (backAcc env a (s * val env b) acc)
    rw [annotV_val env a, annotV_val env b, backV_annot env a, backV_annot env b]

/-- the cost-faithful sweep gives seed × forward rate at every pin -/
theorem tape_sweep (env : Nat → Z) (e : G) (s : Z) (i : Nat) :
    Z.weigh (VG.backV (annotV env e).1 s (fun _ => Z.zero) i) (s * (fwd env i e).r) := by
  rw [backV_annot]
  exact sweep env e s i
end G
end PLC
