/-! PLC.Godel: self-reference as a reading that waits on itself, and Gödel as the case where waiting is not allowed.

The general reading. A reading anchors, or the machine refuses it; in the book θ is that refusal, what
`rate` returns, not a reading. To carry a refusal through propagation this file gives it a constructor, `Rd.theta`
(`Rd`). Negation keeps θ (`lnot`), and its
only fixed reading is θ (`lnot_fixed`). Take any table e : A → A → Rd Bool. If some row a lists the diagonal, the
negation of each sentence's reading of itself, then the row's reading of itself is θ (`diagonal_refuses`). Nothing
breaks: a table can list its own diagonal, at the price of θ there (`lists_own_diagonal`).

The same thing as a process. Sentences read other sentences (`Sen`), and every reading starts at θ and is set by one
propagation step at a time (`run`). The liar, sentence 0 saying "sentence 0 is false", is θ at every step
(`liar_refuses`). A sentence whose chain ends in a literal anchors and stays (`grounded_holds`).

The special case. Forbid θ: every entry of the table anchored. Then no row lists the diagonal (`special`). This is the
shape of Cantor, the halting problem, Tarski and Gödel: an alphabet that must anchor every reading has nowhere to put
the self-reading, so the table is incomplete, or the reading is wrong. Cantor's theorem, for tables of Bool, follows
from `special` by reading each Bool as anchored (`cantor`). Lawvere's fixed-point form, rows matched by agreement at
every point rather than by an equation between functions, so no `funext` (`lawvere`).

Gödel in his own terms, for comparison, not derived from the above: a frame of sentences, implication, a false
sentence, and `box a` read inside as "a is provable". The hypotheses are the toll: `Derivable` (modus ponens, the
Hilbert schemas K and S, the derivability conditions D1 to D3) and `Diagonal` (a diagonal sentence g proved
equivalent, inside, to "g is not provable"). For arithmetic, paying them is the bulk of Gödel's work.
  - `first`: with the derivability conditions and a diagonal sentence g, a frame that proves g proves false.
  - `second`: with the derivability conditions and a diagonal sentence, a frame that proves its own consistency
    proves false.
  - `collapsed`: a frame where everything is proved meets every condition and proves its own consistency, by proving
    false. `bool_model`: one that meets every condition and leaves false and its consistency sentence unproved.
His g is the liar with "provable" for "true". In a frame whose alphabet has no θ it must anchor, and his dichotomy
follows; "true but unprovable" reads g from a second cut, the standard model, across a bridge whose toll (soundness,
or ω-consistency) the short form of the theorem drops.

Prior art: the propagation from θ is Kripke's least fixed point (1975), where the liar is ungrounded; the readings
agree on these cases, while the primitives differ (a truth predicate with a gap there, a reading not yet anchored
here). Instantiating any of this to Lean itself is not done here. -/
namespace PLC
namespace Godel

/-- a reading: anchored, or θ -/
inductive Rd (α : Type) where
  | ok (a : α)
  | theta

/-- negation keeps θ; every case written -/
def lnot : Rd Bool → Rd Bool
  | .ok true => .ok false
  | .ok false => .ok true
  | .theta => .theta

theorem lnot_ok (b : Bool) : lnot (.ok b) = .ok (!b) := by cases b <;> rfl

/-- negation's only fixed reading is θ -/
theorem lnot_fixed : ∀ x : Rd Bool, lnot x = x → x = .theta
  | .ok true, h => nomatch h
  | .ok false, h => nomatch h
  | .theta, _ => rfl

/-- a row that lists the diagonal reads itself as θ -/
theorem diagonal_refuses {A : Type} (e : A → A → Rd Bool) (a : A) (row : ∀ x, e a x = lnot (e x x)) :
    e a a = .theta :=
  lnot_fixed (e a a) (row a).symm

/-- and a table can list its own diagonal, at that price -/
theorem lists_own_diagonal : ∃ e : Unit → Unit → Rd Bool, ∀ x, e () x = lnot (e x x) :=
  ⟨fun _ _ => .theta, fun _ => rfl⟩

/-- sentences: a literal, or the negation of sentence i -/
inductive Sen where
  | lit (b : Bool)
  | neg (i : Nat)

/-- one propagation step: each sentence reads the readings of the step before -/
def step (prog : Nat → Sen) (r : Nat → Rd Bool) (i : Nat) : Rd Bool :=
  match prog i with
  | .lit b => .ok b
  | .neg j => lnot (r j)

/-- every reading starts at θ -/
def run (prog : Nat → Sen) : Nat → Nat → Rd Bool
  | 0 => fun _ => .theta
  | n + 1 => step prog (run prog n)

/-- the liar: sentence 0 says "sentence 0 is false" -/
def liar : Nat → Sen := fun _ => .neg 0

theorem liar_refuses : ∀ n, run liar n 0 = .theta
  | 0 => rfl
  | n + 1 => by
    show lnot (run liar n 0) = .theta
    rw [liar_refuses n]
    rfl

/-- grounded: sentence 0 says "sentence 1 is false", sentence 1 is the literal true -/
def grounded : Nat → Sen := fun i => Nat.rec (.neg 1) (fun _ _ => .lit true) i

theorem grounded_one (n : Nat) : run grounded (n + 1) 1 = .ok true := rfl

theorem grounded_holds (n : Nat) : run grounded (n + 2) 0 = .ok false := by
  show lnot (run grounded (n + 1) 1) = .ok false
  rw [grounded_one]
  rfl

/-- the special case: θ forbidden, every entry anchored, and no row lists the diagonal -/
theorem special {A : Type} (e : A → A → Rd Bool) (anchored : ∀ x y, e x y ≠ .theta) :
    ¬ ∃ a, ∀ x, e a x = lnot (e x x) :=
  fun ⟨a, row⟩ => anchored a a (diagonal_refuses e a row)

/-- Cantor, from the special case: no table on any A lists every map A → Bool -/
theorem cantor {A : Type} (e : A → A → Bool) : ¬ ∀ f : A → Bool, ∃ a, ∀ x, e a x = f x :=
  fun onto => match onto (fun x => !(e x x)) with
    | ⟨a, row⟩ => special (fun x y => .ok (e x y)) (fun _ _ h => nomatch h)
        ⟨a, fun x => by rw [row x, lnot_ok]⟩

/-- Lawvere's form: rows that reach every map, pointwise, force every t to leave a reading unmoved -/
theorem lawvere {A B : Type} (e : A → A → B) (onto : ∀ f : A → B, ∃ a, ∀ x, e a x = f x) (t : B → B) :
    ∃ b, t b = b :=
  match onto (fun a => t (e a a)) with
  | ⟨a, h⟩ => ⟨e a a, (h a).symm⟩

/-- a frame: sentences, implication, a false sentence, the inside reading of provability, and what is proved -/
structure Frame where
  S : Type
  imp : S → S → S
  bot : S
  box : S → S
  Pr : S → Prop

namespace Frame
def neg (s : Frame) (a : s.S) : s.S := s.imp a s.bot
/-- the system's own consistency sentence: false is not provable -/
def con (s : Frame) : s.S := s.neg (s.box s.bot)
end Frame

/-- the toll, part one: modus ponens, K, S, and the derivability conditions -/
structure Derivable (s : Frame) : Prop where
  mp : ∀ {a b : s.S}, s.Pr (s.imp a b) → s.Pr a → s.Pr b
  k : ∀ {a b : s.S}, s.Pr (s.imp a (s.imp b a))
  sx : ∀ {a b c : s.S}, s.Pr (s.imp (s.imp a (s.imp b c)) (s.imp (s.imp a b) (s.imp a c)))
  d1 : ∀ {a : s.S}, s.Pr a → s.Pr (s.box a)
  d2 : ∀ {a b : s.S}, s.Pr (s.imp (s.box (s.imp a b)) (s.imp (s.box a) (s.box b)))
  d3 : ∀ {a : s.S}, s.Pr (s.imp (s.box a) (s.box (s.box a)))

/-- the toll, part two: g is proved equivalent, inside, to "g is not provable" -/
structure Diagonal (s : Frame) (g : s.S) : Prop where
  fwd : s.Pr (s.imp g (s.neg (s.box g)))
  back : s.Pr (s.imp (s.neg (s.box g)) g)

section
variable {s : Frame}

theorem lift (h : Derivable s) {a b : s.S} (pb : s.Pr b) : s.Pr (s.imp a b) := h.mp h.k pb
theorem sapp (h : Derivable s) {y p q : s.S} (f : s.Pr (s.imp y (s.imp p q))) (x : s.Pr (s.imp y p)) : s.Pr (s.imp y q) :=
  h.mp (h.mp h.sx f) x
theorem hs (h : Derivable s) {a b c : s.S} (ab : s.Pr (s.imp a b)) (bc : s.Pr (s.imp b c)) : s.Pr (s.imp a c) :=
  sapp h (lift h bc) ab
theorem bcomb (h : Derivable s) {a b c : s.S} : s.Pr (s.imp (s.imp b c) (s.imp (s.imp a b) (s.imp a c))) := hs h h.k h.sx
theorem contra (h : Derivable s) {x c : s.S} (xc : s.Pr (s.imp x c)) : s.Pr (s.imp (s.neg c) (s.neg x)) :=
  sapp h (bcomb h) (lift h xc)
theorem boxmono (h : Derivable s) {a b : s.S} (ab : s.Pr (s.imp a b)) : s.Pr (s.imp (s.box a) (s.box b)) := h.mp h.d2 (h.d1 ab)

/-- Gödel I, abstract: with the derivability conditions and a diagonal sentence g, a proof of g is a proof of false -/
theorem first (h : Derivable s) {g : s.S} (d : Diagonal s g) (pg : s.Pr g) : s.Pr s.bot :=
  h.mp (h.mp d.fwd pg) (h.d1 pg)

/-- Gödel II, abstract: with the derivability conditions and a diagonal sentence, a system that proves its own
consistency proves false -/
theorem second (h : Derivable s) {g : s.S} (d : Diagonal s g) (pc : s.Pr s.con) : s.Pr s.bot :=
  first h d (h.mp (hs h (contra h (sapp h (hs h (boxmono h d.fwd) h.d2) h.d3)) d.back) pc)
end

/-- the collapsed frame: everything proved -/
def collapsedFrame : Frame := ⟨Unit, fun _ _ => (), (), fun _ => (), fun _ => True⟩

theorem collapsed :
    Derivable collapsedFrame ∧ Diagonal collapsedFrame () ∧ collapsedFrame.Pr collapsedFrame.con
      ∧ collapsedFrame.Pr collapsedFrame.bot :=
  ⟨⟨fun _ _ => ⟨⟩, ⟨⟩, ⟨⟩, fun _ => ⟨⟩, ⟨⟩, ⟨⟩⟩, ⟨⟨⟩, ⟨⟩⟩, ⟨⟩, ⟨⟩⟩

/-- Bool implication, every case written -/
def bimp : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => true
  | false, false => true

/-- a frame over Bool where box reads every sentence as provable -/
def boolFrame : Frame := ⟨Bool, bimp, false, fun _ => true, fun a => a = true⟩

theorem bool_mp {a b : Bool} (f : bimp a b = true) (x : a = true) : b = true := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion f | exact Bool.noConfusion x

theorem bool_k {a b : Bool} : bimp a (bimp b a) = true := by cases a <;> cases b <;> rfl
theorem bool_s {a b c : Bool} : bimp (bimp a (bimp b c)) (bimp (bimp a b) (bimp a c)) = true := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_derivable : Derivable boolFrame :=
  ⟨bool_mp, bool_k, bool_s, fun _ => rfl, rfl, rfl⟩

/-- the derivability conditions and a diagonal sentence hold, and the frame neither proves false nor proves its own
consistency: the hypotheses of `second` can hold where its conclusion has nothing to fire on -/
theorem bool_model :
    Derivable boolFrame ∧ Diagonal boolFrame false ∧ ¬ boolFrame.Pr boolFrame.bot
      ∧ ¬ boolFrame.Pr boolFrame.con :=
  ⟨bool_derivable, ⟨rfl, rfl⟩, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

end Godel
end PLC
