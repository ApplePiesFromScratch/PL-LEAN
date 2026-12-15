import PLC.StmtPrice

/-! Plants.StmtPrice: the funext step, planted where plants live.
Pointwise agreement maxN = max is axiom-free (PLC.StmtPrice.maxN_eq_max);
function equality bills Quot.sound. The plant exists so the audit can
price the step from agreement to identity (rigor's IDENTITY_VECTOR). -/

namespace Plants

theorem stmtprice_maxN_eq_max_funext : PLC.StmtPrice.maxN = Nat.max :=
  funext fun a => funext fun b => PLC.StmtPrice.maxN_eq_max a b

/-- planted: two true statements joined with neither direction using its premise; tools/iffuse.py must flag it -/
theorem iff_unlinked : (0 : Nat) = 0 ↔ (1 : Nat) = 1 := ⟨fun _ => rfl, fun _ => rfl⟩

end Plants

