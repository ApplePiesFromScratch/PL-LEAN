import PLC
import Desk.Show
/-! Desk only: printing valQ, rateQ and backQ as Int pairs. -/
namespace Desk
open PLC PLC.GD
def pair (q : Z × Z) : String := s!"{toInt q.1} {toInt q.2}"
def lineDiv (k : Nat) (l : List Int) (e : GD) : String :=
  let env := envOf l
  match valQ env e with
  | .divByStill => s!"{k} refuse"
  | .ok v =>
    let f := [0, 1, 2].map fun i => match rateQ env i e with | .ok q => pair q | .divByStill => "refuse"
    let b := [0, 1, 2].map fun i => match backQ env i e with | .ok q => pair q | .divByStill => "refuse"
    s!"{k} ok {pair v} {String.intercalate " " f} {String.intercalate " " b}"
end Desk
