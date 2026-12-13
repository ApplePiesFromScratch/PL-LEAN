import PLC.Godel
/-! Planted: "Lean is invalid", proved in Lean. The only route in this file set is a decree: an axiom stating false.
From it every sentence follows, "Lean is valid" with the rest, so the verdict carries nothing. The audit must print
`Plants.decree` on `lean_invalid`, and the gate must refuse it. Gödel's second theorem (`PLC.Godel.second`) is the
other side: a frame meeting the derivability conditions with a diagonal sentence that proves its own consistency
proves false. -/
namespace Plants
axiom decree : False
theorem lean_invalid : (0 : Nat) = 1 := decree.elim
theorem lean_valid : (0 : Nat) ≠ 1 := decree.elim
end Plants
