import PLC
/-! Desk only (not part of PLC): reading pairs as Int for printing. -/
namespace Desk
open PLC PLC.G
def toInt (a : Z) : Int := (a.p : Int) - (a.n : Int)
def ofInt : Int → Z
  | .ofNat k => Z.ofNat k
  | .negSucc k => Z.negOf (k + 1)
def envOf (l : List Int) : Nat → Z := fun k => ofInt (l.getD k 0)
def line (k : Nat) (l : List Int) (e : G) : String :=
  let env := envOf l
  let fr := [0, 1, 2].map fun i => toString (toInt (fwd env i e).r)
  let br := [0, 1, 2].map fun i => toString (toInt (backAcc env e Z.one (fun _ => Z.zero) i))
  s!"{k} {toInt (val env e)} {String.intercalate " " fr} {String.intercalate " " br}"
end Desk
