import PLC.Z
/-! PLC.Graph: rates carried forward through a graph, and the backward sweep. The sweep's outputs agree with those of
  reverse-mode differentiation (backpropagation); what each takes as primitive differs (rigor docs/CONFLATIONS.md M3).

A graph is built from pins (readings fed from outside), literals, + and ×. Nothing here is a function of an
independent variable: a pin is a reading, and "the rate against pin i" means pin i's rate channel is 1 and every
other pin's is 0 (isolate).

  forward (the calculus step): carry a reading (value, rate) through the graph by the diary's rules: add channels for
    +, mix (Leibniz) for ×. One pass per pin.
  backward (the sweep): send a seed ratio against the arrows. Through + it goes to both inputs unchanged;
    through × it is scaled by the other input's value. A pin collects what reaches it. `back` here is the rule, as a
    function of the pin, and it recomputes values; it is not one pass. The one-sweep, values-stored form is
    `VG.backV` in PLC/Tape.lean, proved equal.

Theorem `back_fwd`: for every graph, every assignment, pin and seed, the backward pass gives exactly the seed times
the forward rate. In load-rule terms: × along a path (each step's local ratio), + across paths. Both passes are the
same path sum, read from opposite ends. -/
namespace PLC

structure R where
  v : Z
  r : Z

namespace R
def add (a b : R) : R := ⟨a.v + b.v, a.r + b.r⟩
def mix (a b : R) : R := ⟨a.v * b.v, a.r * b.v + a.v * b.r⟩
end R

inductive G where
  | pin (j : Nat)
  | lit (c : Z)
  | add (a b : G)
  | mul (a b : G)

namespace G

def val (env : Nat → Z) : G → Z
  | pin j => env j
  | lit c => c
  | add a b => val env a + val env b
  | mul a b => val env a * val env b

/-- the calculus step: isolate pin i (rate 1), every other pin rate 0, carry readings forward -/
def fwd (env : Nat → Z) (i : Nat) : G → R
  | pin j => ⟨env j, if j = i then Z.one else Z.zero⟩
  | lit c => ⟨c, Z.zero⟩
  | add a b => R.add (fwd env i a) (fwd env i b)
  | mul a b => R.mix (fwd env i a) (fwd env i b)

/-- the backward sweep: a seed s sent against the arrows; what reaches pin i -/
def back (env : Nat → Z) : G → Z → Nat → Z
  | pin j, s, i => if j = i then s else Z.zero
  | lit _, _, _ => Z.zero
  | add a b, s, i => back env a s i + back env b s i
  | mul a b, s, i => back env a (s * val env b) i + back env b (s * val env a) i

theorem fwd_v (env : Nat → Z) (i : Nat) : ∀ e : G, (fwd env i e).v = val env e
  | pin _ => rfl
  | lit _ => rfl
  | add a b => by
    show (fwd env i a).v + (fwd env i b).v = val env a + val env b
    rw [fwd_v env i a, fwd_v env i b]
  | mul a b => by
    show (fwd env i a).v * (fwd env i b).v = val env a * val env b
    rw [fwd_v env i a, fwd_v env i b]

theorem back_fwd (env : Nat → Z) (i : Nat) : ∀ (e : G) (s : Z), back env e s i = s * (fwd env i e).r
  | pin j, s => by
    show (if j = i then s else Z.zero) = s * (if j = i then Z.one else Z.zero)
    exact if h : j = i then by rw [if_pos h, if_pos h, Z.mul_one]
      else by rw [if_neg h, if_neg h, Z.mul_zero]
  | lit _, s => (Z.mul_zero s).symm
  | add a b, s => by
    show back env a s i + back env b s i = s * ((fwd env i a).r + (fwd env i b).r)
    rw [back_fwd env i a s, back_fwd env i b s, Z.left_distrib]
  | mul a b, s => by
    show back env a (s * val env b) i + back env b (s * val env a) i =
      s * ((fwd env i a).r * (fwd env i b).v + (fwd env i a).v * (fwd env i b).r)
    rw [back_fwd env i a, back_fwd env i b, fwd_v env i a, fwd_v env i b, Z.left_distrib,
      Z.mul_assoc, Z.mul_assoc, Z.mul_comm (val env b) (fwd env i a).r]

end G
end PLC
