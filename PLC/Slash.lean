/-! PLC.Slash: the diary's single operator, P / G → Q, built once, with the connectives read off it.

A pattern is a reading at each of three places (`Pat`). A field G says, for each place, which places it reaches.
`slash P G` reads, at each place, whether P holds at every place G reaches from there: pattern P, propagated through
field G, reconfigured into Q. The six connectives the diary lists come out as fields, with one given pattern, the
pattern false everywhere (`bot`):
  - the field that reaches only the place itself gives P back (`slash_same`);
  - implication is `slash Q` through the field that reaches only the place itself, and only where P holds (`imp_is`);
  - not is implication into `bot` (`neg_is`); or and and follow (`or_is`, `and_is`);
  - necessarily is `slash` through an accessibility field, possibly is not-necessarily-not (`dia_is`).
The toll: the value space is two-valued and holds `bot`. Or and and come from implication and `bot` by double
negation, which a two-valued space has; in intuitionistic logic the connectives are independent of each other
(McKinsey, 1939), so there they are not special cases of implication. Prior art: this `slash` is the residual of a
relation (the modal box as a residual; Ward and Dilworth 1939, Lambek 1958 for "/" as residuation), and Sheffer (1913)
gave one operator for the two-valued connectives. The diary's operator and these agree on the outputs proved here;
the primitives they start from are not read here.

Here P and G are separate inputs, as a function's signature needs; the diary holds that the cut between them is
grammar's. The framework's modal engine (`kernel/modal/slash.py`) checks the same readings against its own evaluator
on every frame of its census. -/
namespace PLC
namespace Slash

inductive W where
  | a
  | b
  | c

/-- a pattern: a reading at each place -/
structure Pat where
  a : Bool
  b : Bool
  c : Bool

def Pat.at (p : Pat) : W → Bool
  | .a => p.a
  | .b => p.b
  | .c => p.c

/-- P through G: at w, P holds at every place G reaches from w -/
def slash (P : Pat) (G : W → W → Bool) : Pat :=
  let go (w : W) := (!G w .a || P.a) && (!G w .b || P.b) && (!G w .c || P.c)
  ⟨go .a, go .b, go .c⟩

def same : W → W → Bool
  | .a, .a => true
  | .a, .b => false
  | .a, .c => false
  | .b, .a => false
  | .b, .b => true
  | .b, .c => false
  | .c, .a => false
  | .c, .b => false
  | .c, .c => true

/-- the field that reaches only the place itself, and only where P holds -/
def onlyWhere (P : Pat) (w v : W) : Bool := same w v && P.at v

def bot : Pat := ⟨false, false, false⟩
def imp (P Q : Pat) : Pat := slash Q (onlyWhere P)
def neg (P : Pat) : Pat := imp P bot
def or' (P Q : Pat) : Pat := imp (neg P) Q
def and' (P Q : Pat) : Pat := neg (imp P (neg Q))
def box (R : W → W → Bool) (P : Pat) : Pat := slash P R
def dia (R : W → W → Bool) (P : Pat) : Pat := neg (box R (neg P))

theorem slash_same (P : Pat) : slash P same = P := by
  cases P with
  | mk x y z => cases x <;> cases y <;> cases z <;> rfl

theorem imp_is (P Q : Pat) : imp P Q = ⟨!P.a || Q.a, !P.b || Q.b, !P.c || Q.c⟩ := by
  cases P with
  | mk x y z => cases Q with
    | mk u v t => cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> cases t <;> rfl

theorem neg_is (P : Pat) : neg P = ⟨!P.a, !P.b, !P.c⟩ := by
  cases P with
  | mk x y z => cases x <;> cases y <;> cases z <;> rfl

theorem or_is (P Q : Pat) : or' P Q = ⟨P.a || Q.a, P.b || Q.b, P.c || Q.c⟩ := by
  cases P with
  | mk x y z => cases Q with
    | mk u v t => cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> cases t <;> rfl

theorem and_is (P Q : Pat) : and' P Q = ⟨P.a && Q.a, P.b && Q.b, P.c && Q.c⟩ := by
  cases P with
  | mk x y z => cases Q with
    | mk u v t => cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> cases t <;> rfl

theorem slash_at (P : Pat) (G : W → W → Bool) (w : W) :
    (slash P G).at w = ((!G w .a || P.a) && (!G w .b || P.b) && (!G w .c || P.c)) := by
  cases w <;> rfl

theorem neg_at (P : Pat) (w : W) : (neg P).at w = !(P.at w) := by
  rw [neg_is]; cases w <;> rfl

/-- possibly: some place R reaches holds P -/
theorem dia_is (R : W → W → Bool) (P : Pat) (w : W) :
    (dia R P).at w = ((R w .a && P.a) || (R w .b && P.b) || (R w .c && P.c)) := by
  show (neg (slash (neg P) R)).at w = _
  rw [neg_at, slash_at, neg_is]
  cases P with
  | mk x y z =>
    show (!((!R w .a || !x) && (!R w .b || !y) && (!R w .c || !z))) = ((R w .a && x) || (R w .b && y) || (R w .c && z))
    generalize R w .a = r1
    generalize R w .b = r2
    generalize R w .c = r3
    cases r1 <;> cases r2 <;> cases r3 <;> cases x <;> cases y <;> cases z <;> rfl

end Slash
end PLC
