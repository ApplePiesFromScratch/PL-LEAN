import PLCTac
import PLC.Z
/-! R4: plring proves true identities and refuses a false one (the refusal message is pinned by #guard_msgs). -/
open PLC
example (x1 x2 y1 y2 c1 c2 : Nat) :
    (x1 * y1 + x2 * y2) * c1 + (x1 * y2 + x2 * y1) * c2 = x1 * (y1 * c1 + y2 * c2) + x2 * (y1 * c2 + y2 * c1) := by
  plring
example (a b : Z) : (a * b).p = (b * a).p := by plring
example (a b c : Z) : (a * (b + c)).n = (a * b + a * c).n := by plring
example (a b : Nat) : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by plring

/-- error: plring: the two sides get different labels (this proves nothing either way) -/
#guard_msgs in
example (a b : Nat) : a + b = b + a + 1 := by plring
