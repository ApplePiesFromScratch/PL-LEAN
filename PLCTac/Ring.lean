import Lean
import PLC.Ring
/-! plring: proves a Nat equation by reflection. It reads both sides into PLC.Ring.E (anything that is not +, ×
or a numeral, after unfolding, becomes an atom), and closes the goal with `PLC.Ring.sound`. The kernel then
re-checks the whole term: the tactic is a route, not a witness, and the only fact used is the soundness theorem.
Lives outside PLC: it writes proofs, it is never part of one. -/
open Lean Meta Elab Tactic

namespace PLCTac

partial def reify (atoms : IO.Ref (Array Expr)) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    return mkApp2 (mkConst ``PLC.Ring.E.add) (← reify atoms a) (← reify atoms b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    return mkApp2 (mkConst ``PLC.Ring.E.mul) (← reify atoms a) (← reify atoms b)
  | (``Nat.add, #[a, b]) =>
    return mkApp2 (mkConst ``PLC.Ring.E.add) (← reify atoms a) (← reify atoms b)
  | (``Nat.mul, #[a, b]) =>
    return mkApp2 (mkConst ``PLC.Ring.E.mul) (← reify atoms a) (← reify atoms b)
  | (``OfNat.ofNat, #[_, n, _]) =>
    match n.rawNatLit? with
    | some k => return mkApp (mkConst ``PLC.Ring.E.lit) (mkRawNatLit k)
    | none => atom e
  | _ =>
    match e.rawNatLit? with
    | some k => return mkApp (mkConst ``PLC.Ring.E.lit) (mkRawNatLit k)
    | none =>
      let e' ← whnfD e
      if e' != e then reify atoms e' else atom e
where
  atom (e : Expr) : MetaM Expr := do
    let as ← atoms.get
    for h : k in [0:as.size] do
      if ← isDefEq as[k] e then return mkApp (mkConst ``PLC.Ring.E.atom) (mkRawNatLit k)
    atoms.set (as.push e)
    return mkApp (mkConst ``PLC.Ring.E.atom) (mkRawNatLit as.size)

elab "plring" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← whnfR (← goal.getType)
  let t ← if t.isEq then pure t else whnfD t
  let some (_, lhs, rhs) := t.eq? | throwError "plring: goal is not an equation"
  let atoms ← IO.mkRef (#[] : Array Expr)
  let el ← reify atoms lhs
  let er ← reify atoms rhs
  let as ← atoms.get
  let l ← mkListLit (mkConst ``Nat) as.toList
  let ρ := mkLambda `i .default (mkConst ``Nat) (mkAppN (mkConst ``PLC.Ring.at') #[l, mkBVar 0])
  let nl := mkApp (mkConst ``PLC.Ring.norm) el
  let nr := mkApp (mkConst ``PLC.Ring.norm) er
  unless ← withTransparency .all (isDefEq nl nr) do
    throwError "plring: the two sides get different labels (this proves nothing either way)"
  let h ← mkEqRefl nl
  let pf := mkAppN (mkConst ``PLC.Ring.sound) #[ρ, el, er, h]
  unless ← isDefEq (← inferType pf) (← goal.getType) do
    throwError "plring: reading back the expressions did not give the goal"
  goal.assign pf

end PLCTac
