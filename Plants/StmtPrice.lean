import PLC.StmtPrice
import Price

/-! Plants.StmtPrice: the funext step, planted where plants live.
Pointwise agreement maxN = max is axiom-free (PLC.StmtPrice.maxN_eq_max);
function equality bills Quot.sound. The plant exists so the audit can
price the step from agreement to identity (IDENTITY_VECTOR). -/

namespace Plants

theorem stmtprice_maxN_eq_max_funext : PLC.StmtPrice.maxN = Nat.max :=
  funext fun a => funext fun b => PLC.StmtPrice.maxN_eq_max a b

end Plants

#bill Plants.stmtprice_maxN_eq_max_funext
