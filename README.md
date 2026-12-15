# PL-LEAN

[![check](https://github.com/ApplePiesFromScratch/PL-LEAN/actions/workflows/check.yml/badge.svg)](https://github.com/ApplePiesFromScratch/PL-LEAN/actions/workflows/check.yml)

By James Pugmire. Formalised in Lean, Python and C with Claude (Anthropic) as a research peer; see [Authorship](https://github.com/ApplePiesFromScratch/framework/blob/main/AUTHORSHIP.md).

Propagation Logic (James Pugmire) in Lean 4, built on the kernel alone, plus a bare-metal C implementation checked
against it.

Every result here is checked by Lean's kernel, and none depends on `propext`, `Quot.sound` or `Classical.choice`.
Those axioms enter Lean only through library proofs (`simp`, `omega`, and several core lemmas), so this project
proves its own arithmetic and refuses any proof that carries an axiom.

```
sh check.sh      # Lean build, axiom audit, gate, benches in Lean, C (also under UBSan) and Python
```

Requirements: Lean 4.36 (elan installs it from `lean-toolchain`), Python 3, gcc. CI runs `check.sh` on every push.

## What it builds

### 1. A foundation without axioms (`PLC/Nat.lean`, `PLC/Z.lean`, `PLC/ZDiv.lean`)

- **Counting.** Commutativity, associativity, distributivity and cancellation, each proved by induction from how
  + and × are built.
- **Signed counts.** A signed count is a relation between two counts, a gain and a loss: (p, n) reads p − n. No
  quotient is taken. The ring laws hold as exact equalities of pairs. A weigh (p₁ + n₂ = p₂ + n₁) reads a pair; it is
  a congruence and transitive.
- **No zero divisors.** If neither x nor y is still (gain = loss), neither is x·y.

### 2. Readings, rates and the backward sweep (`PLC/Graph.lean`, `PLC/Learn.lean`, `PLC/Tape.lean`)

- **Readings.** A reading is (value, rate). A graph is built from pins (readings fed from outside), literals, + and
  ×. Nothing is a function of an independent variable. "The rate against pin i" means pin i's rate slot is 1 and
  every other pin's is 0.
- **Forward.** Readings carried through the graph: + adds the channels; × mixes them, (a,b)(c,d) = (ac, ad + bc).
- **Backward.** A seed sent against the arrows: through + it passes unchanged, through × it is scaled by the other
  input's value, and pins collect what reaches them.
- **`back_fwd`.** For every graph, assignment, pin and seed, the backward sweep gives exactly the seed times the
  forward rate. Both are the same path sum read from opposite ends: × along a path, + across paths.
- **`VG.backV`.** Values computed once and stored on the tree, then one sweep fills every pin. Proved equal (`tape_sweep`).
- **Worked runs, checked by the kernel:**
  - x⁵ at 4 has rate 1280, both ways.
  - A squared error at w = 1 is 9, with rate −18.
  - One step with the anchored ratio 1/18 moves w to 2, where the error is 0. The update is a cross-multiplied
    equation, with no division.

### 3. Division: a ratio is formed only between two readings (`PLC/Div.lean`)

- **Nothing divides inside the graph.** Every node carries a numerator graph and a denominator graph; a division
  swaps channels: a/b = (Na·Db) over (Da·Nb).
- **The ratio is read once, at the end.** The rate of a quotient is (N′·D − N·D′) over D·D.
- **Every division node checks for θ.** A divisor whose value is still answers `divByStill`, a named refusal.
  Checking only at the end is not enough. In 1/(1/0) the zero lands in a numerator, the final bottom is anchored, and
  a ratio read only at the end would print 0 where the graph has no value (`hidden_refusal`).
- **Backward and forward agree.** They give the same quotient rate, and refuse together (`backQ_rateQ`).
- **Worked run:** x/(x+1) at 2 has value 2/3 and rate 1/9.

### 4. `plring`: polynomial identities by computation (`PLC/Ring.lean`, `PLCTac/`)

- **Normal forms are labels.** `norm` sorts monomials and combines coefficients. Choosing a normal form is choosing
  a representative, so a matching normal form proves nothing on its own.
- **`sound` is the only exit.** Matching labels imply equal values for every assignment, proved with no axioms.
- **`broken` shows why.** It is a normaliser that drops coefficients, and the kernel exhibits two expressions with
  different values that share its label.
- **The tactic is a route, not a witness.** `plring` reads a goal into expressions and closes it with `sound`; the
  kernel re-checks the whole term. `Tests/Ring.lean` pins its refusal of a false identity.

### 5. Conflations: agreement on a narrow alphabet read as identity (`PLC/Conflate.lean`, `bench/conflate.py`)

Each conflation is two operations that agree on a narrow alphabet (proved) and differ on a wider one (a witness).

| | Two operations | Agree on | Differ at |
|---|---|---|---|
| K1 | AND as product / as min | {0, 1} | (½, ½) |
| K2 | truncated / signed subtraction | a = b + k | 2 − 5 |
| K3 | 8-bit wrapping / counting + | a + b < 256 | 200 + 100 |
| K4 | rotations composed in either order | the plane (exact) | space: entry −20 vs −12 |
| K5 | "rate of a product = product of rates" / mix | still readings | x·x at 3: 1 vs 6 |
| K6 | compare per group / compare totals (Simpson) | — | A wins each group, B the total |
| K7 | energy (dot) / torque (cross) | the same unit | r ⟂ F: 0 vs 1 |
| K8 | forward rates / backward rates | the output | cost: P pins forward = P × backward |
| K11 | u + v / (u+v)/(1+uv) | uv = 0 | 1/10 + 1/10 |
| K12 | refuse per division / refuse at the end | anchored divisors | 1/(1/0) |

### 6. Agreement without identity (`PLC/Identity.lean`)

- **Same readings, two graphs.** `x + x` and `2 × x` are built from different moves and give the same reading for every
  assignment of the pins and every pin (`agree_everywhere`); they are two graphs (`distinct`). Both carry no axioms.
- **The step to "one procedure" has a price.** Turning that agreement into an equation between the two procedures
  takes `funext`, which Lean derives from `Quot.sound`. A plant takes the step (`Plants.fun_identity`) and the audit
  shows `Quot.sound` on it and on nothing here.
- **Identity as stable output.** Read as stable output under perturbation of the inputs, the two graphs are one;
  the record of moves each is built from, their loaded history, tells them apart (`history_tells`).
- **The nudge.** (0; 1), still in value and moving in rate, mixed with itself reads (0; 0) (`nudge_mix_self`). Dual
  numbers are given an ε with ε² = 0 and derive their product from it; in the calculus mix is given, one of the three moves (the Lean defines it on
  pairs of signed counts, `R.mix`), and the nudge is one reading
  among others. The property has a reading as an output; the order of derivation is where the two differ.

### 7. Bridges, and the toll (`PLC/Bridge.lean`, `tools/tolls.py`)

- **A crossing, described.** Two readings of the same input, a toll, and a proof that the readings agree where the
  toll is paid (`Crossing`). Where the readings differ the toll is unpaid (`unpaid`), and the toll-free statement
  fails there (`no_free_crossing`).
- **Division as one.** Cut A refuses at every division node; cut B reads one ratio at the end and refuses only if the
  final denominator is still (`cutB`). Where cut A answers, cut B gives the same pair (`crossing`). Put cut B's own
  test, an anchored final denominator, in the toll's place and the statement fails (`toll_dropped`); 1/(1/0) is the
  input (`witness_differs`).
- **Paid by stipulation.** Total division reads the refusal as (0, 0) (`stipulated`), and under the cross-multiplied
  test (0, 0) reads the same ratio as every pair (`stipulated_any`). All of these carry no axioms.
- **The toll check.** `#tolls` (in `Price.lean`) has Lean print each theorem's hypotheses as the kernel holds them,
  into `tolls.txt`. `tools/tolls.py` finds each paragraph that cites a theorem and looks there for a wording of each
  hypothesis, recorded in `tools/toll_words.txt`. A missing wording is reported as DROPPED; a hypothesis with no
  recorded wording is reported as UNWORDED, a refusal, since the script cannot say what the prose owes. It reads only
  paragraphs that cite a theorem by name, and finds a wording, not whether the sentence keeps it as a condition.

### 8. Self-reference, and Gödel as the case without θ (`PLC/Godel.lean`)

- **A reading that waits on itself is refused.** The Lean carries the refusal as a constructor, `Rd.theta`, so it
  can propagate; in the book θ is what `rate` returns, not a reading. If a row of any table e : A → A → (Bool or θ) lists the diagonal, the
  negation of each sentence's reading of itself, that row reads itself as θ (`diagonal_refuses`). A table can list its
  own diagonal, at that price (`lists_own_diagonal`).
- **As a process.** Every reading starts at θ and is set one propagation step at a time. The liar is θ at every step
  (`liar_refuses`); a sentence whose chain ends in a literal anchors and stays (`grounded_holds`). These readings agree
  with Kripke's least fixed point (1975) on these cases; the primitives differ.
- **The special case.** With θ forbidden, every entry anchored, no row lists the diagonal (`special`): the shape of
  Cantor, halting, Tarski and Gödel. Cantor's theorem is derived from it (`cantor`).
- **Gödel in his own terms, for comparison.** With the derivability conditions and a diagonal sentence as the stated
  toll, a frame that proves g proves false (`first`), and a frame that proves its own consistency proves false
  (`second`). A frame where everything is proved meets every condition (`collapsed`); a frame over Bool meets them
  and leaves false unproved (`bool_model`). All axiom-free. Instantiating a frame to Lean itself is not done.
- **"Lean is invalid", in Lean.** `Plants.lean_invalid` and `Plants.lean_valid` are both proved, from one axiom
  stating false; the audit prints `Plants.decree` on each.

### 9. One operator (`PLC/Slash.lean`)

- **P / G → Q, built once.** `slash P G` reads, at each of three places, whether P holds at every place the field G
  reaches from there. The field reaching only the place itself gives P back (`slash_same`).
- **The connectives as fields.** Implication is `slash` through the field reaching only the place itself, and only
  where P holds (`imp_is`); not, or and and follow with one given pattern, false everywhere (`neg_is`, `or_is`,
  `and_is`); necessarily is `slash` through an accessibility field and possibly is not-necessarily-not (`dia_is`).
  Axiom-free, for every pattern. The framework's `kernel/modal/slash.py` checks the same readings against its modal
  engine on every frame of its census.
- **The toll.** A two-valued value space holding false: or and and come from implication by double negation. In
  intuitionistic logic the connectives are independent (McKinsey, 1939). Prior art: `slash` is the residual of a
  relation (Ward and Dilworth 1939; Lambek 1958 writes residuation as "/"), and Sheffer (1913) gave one operator for
  the two-valued connectives.

### 10. What a bridge between two statements costs (`PLC/StmtPrice.lean`, from Baxter's lab)

- **A bridge, priced.** Two statements are bridged when both implications are proved, each direction using its
  premise, on a stated cut; the audit bills each bridge. A bridge is not identity: the valQ and nd forms of
  (a/b)·b = a are bridged where the divisor is not still (`equiv_cond`) and split without that cut, at the input
  where one refuses and the other answers (`not_equiv_uncond`).
- **Two real pairs.** The forward rate and the back sweep of x⁵ weigh 5x⁴ for every input, bridged through
  `G.back_fwd` (`equiv_fwd_back5`); the rate and the back sweep of x/(x+1) weigh 1/(x+1)² where x+1 is not still,
  bridged through `GD.backQ_rateQ` (`equiv_rate_back`). Without the cut both forms are false, and two false forms
  are bridged by their falsity alone (`equiv_uncond_vacuous`), billed like the rest.
- **Baxter's recursion and core's max.** `maxN_eq_max` reads core's max at every input, axiom-free; the step to
  equal functions costs `Quot.sound` (`Plants.stmtprice_maxN_eq_max_funext`). Read through the bridge, max + min =
  a + b bills 39 theorems and no axioms, against 73 and `propext` through core's lemmas.
- **The premise check.** `#iffuse` (in `Price.lean`) prints, for every ↔ in PLC, whether each direction uses its
  premise; `tools/iffuse.py` refuses a direction that does not, since any two true statements are joined that way.
  The plant `Plants.iff_unlinked` must be caught. It reads whether a premise is used, not what for. The bars L1, L2
  and L7 are read from the audit by the gate (check B1).

### 11. A C version (`bench/`)

- **`tape.c`.** A graph as a tape in post-order, with int64 readings, no heap and no float: forward rates per pin,
  then one backward sweep.
- **`tape_div.c`.** Numerator and denominator channels on shared nodes, refusing per division node.
- **Overflow is refused by name** ("overflow"), never wrapped. It is not θ: θ is a ratio with no anchor; overflow is
  a value outside the alphabet.

The bench checks C, C under UBSan, Lean (`#eval`) and Python against each other on 300 random graphs, and the
division bench against the textbook quotient rule. Each has a planted fault that must change its output.

## What the audit shows about Lean itself

`Price.lean` lists, for every declaration, the axioms it depends on (`collectAxioms`) and the distinctions it stands
on (constructors, types, definitions). `#why` traces a path to an axiom. `#leans` lists the outside theorems a body of
work reaches. Some readings:
- Lean reports axioms, and does not price distinctions: an axiom-free theorem still stands on dozens of constructors.
- Core lemmas such as `Int.mul_comm`, `Nat.mul_assoc` and `Int.add_comm` are proved through `eq_self`, so they cost
  propext.
- A wildcard pattern over constructors compiles through a binary AND on the constructor index, and its termination
  proof costs propext. Here every case is written out.
- `mk.inj` (if equal, the fields are equal) is free. `mk.injEq` (equality is equality of the fields) costs propext.
- Completing a number from agreeing rules (a quotient) costs `Quot.sound`. A rule that keeps its stage and its proof
  needs none of the three axioms.

## Layout

| Path | What |
|---|---|
| `PLC/` | the foundation, readings, graphs, division, the ring procedure, conflations |
| `PLCTac/` | `plring` (writes proofs; never part of one) |
| `Plants/` | planted faults the gate must flag: `simp`, `omega`, core `Nat.mul_assoc`, `sorry`, an unused axiom, and `funext` taking agreement to identity (`Quot.sound`) |
| `Price.lean`, `Audit.lean`, `Leans.lean` | the axiom auditor |
| `IffUse.lean`, `iffuse.txt`, `tools/iffuse.py` | every ↔ in PLC, and whether each direction uses its premise |
| `Tolls.lean`, `tolls.txt`, `tools/tolls.py`, `tools/toll_words.txt` | each theorem's hypotheses, and the check that prose citing it words them |
| `Desk/`, `bench/` | Lean printers; the C tapes, the generators, the comparers |
| `tools/` | the gate (`check.py`), `casecheck.py`, `wordlint.py`, `ledger.py` |
| `ledger/` | claims sealed before they are run, and the results |

## Authorship

The model is James Pugmire's: Propagation Logic (V, G, θ and the operator P/G→Q), the rate calculus with no
independent variable, de-reification, the error mechanics, relational mechanics and the useful pattern, and the
pedagogy. He built the logic and the calculus first, as an independent researcher. The formalisation in Lean, Python
and C was built with Claude (Anthropic) as a research peer: James set the rules, saw where a frame was wrong before
it was computed, and caught the reifications Claude's defaults kept reintroducing; Claude carried the frame into code
and ran the checks. The planted faults, sealed kill lines and audits here are his method for catching those errors. Full statement: [AUTHORSHIP.md](https://github.com/ApplePiesFromScratch/framework/blob/main/AUTHORSHIP.md).

MIT (see LICENSE).
