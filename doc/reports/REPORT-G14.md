# Report: step G14 (numerals in closed pairs, and claims for programs without unknowns)

22 December 2026 · brief: `doc/TASK-G14.md` · design: `doc/DESIGN.md` D34, D32 (not edited) · trace: `doc/trace/G14.md`

**Status: all four parts done, in one pull request. 36 of the 40 kinds have everything.** It was 28 after step G13 and 30 after step A8, which completed the two public numbers of G14.4. The four that remain are the pairs of G14.3, each refused by its own cause; that they are not served is the brief's decision (Y5). Axioms: at most `propext`, `Quot.sound`. No `sorry`.

## 1. The table

| Input | Result | Private binding | Guard | Before | Now | By |
| --- | --- | --- | --- | --- | --- | --- |
| closed | number | none | no | no claims | everything | G14.2 |
| closed | number | deterministic | no | no claims | everything | G14.2 |
| closed | number | always failing | no | no claims | everything | G14.2 |
| closed | pair | none | no | nothing | everything | G14.1, G14.2 |
| closed | pair | deterministic | no | nothing | everything | G14.1, G14.2 |
| closed | pair | deterministic | yes | nothing | everything | G14.1 |
| closed | pair | none | yes | nothing | nothing: "a guard over no variable has to be evaluated" | G14.3 |
| closed | pair | choice | yes | nothing | nothing: "the choice comes before the pair" | G14.3 |
| closed | pair | always failing | no | nothing | nothing: "demand on something that fails" | G14.3 |
| closed | pair | always failing | yes | nothing | nothing: "no pair is left" | G14.3 |

The other 30 rows are unchanged (Y7).

## 2. Which of the four causes has a user's program behind it

**One: the choice before the pair.** I ran the pairing's shape check and its guard reader over every closed query with a pair result that the build has (209, tests included) and sorted the refusals:

| Cause | Programs refused for it, outside the table and this step's tests |
| --- | --- |
| the choice comes before the pair | 11, and at least five of them are programs a user would write: `P11Surface.gB` and `gC`, `P11Alias.m6`, `m7`, `m8`. Each opens a free pair with `match` and then constrains its fields: `match p with \| (a, b) => atom!(1 ≤ a) &> (a, b)`. The choice is the pair's only constructor, so it is a choice of one alternative |
| a guard over no variable | none |
| demand on something that fails | none (this one is decided after the shape check; no older test's message moved with it) |
| no pair is left | none |

The scan also showed a cause that isn't one of the four and has natural programs too: an atom on number bindings with no pair in it, as in `let a := free; let b := free; atom!(1 ≤ a) &> (a, b)` (`P11Surface.gD`, `P10Tests.pairG3`, `G8Tests.pqNoAt`).

## 3. G14.1: a numeral in a field

- A constant field is an equality with the constant (Y1). `FS.det` and `FC.det` (`Cleap/Bridge/G14Numeral.lean`) read a field whose source term is deterministic and whose runtime term reads the same value. The realisation has no root for it, and the graph has no unknown: `(0, 1)` has the graph `v = (0, 1)`.
- A shared `succ^k 0` is one number for every field that reads it, and a successor of such a binding is too. `let y := 1; let z := y + 1; (z + 1, y)` has the graph `v = (3, 1)`.
- An atom over numerals only is evaluated (Y3). The lifted program posts an atom without terms, whose constant is the sum. `guard_numerals` relates it to the source atom, and the graph shows the evaluated condition: `1 ≤ 3 ∧ v = (1, 1)`, or `4 ≤ 1 ∧ v = (1, 1)` for one that can't hold.
- `(1, y)` with `y` unknown has the graph `∃ y, v = (1, y)`. By the same reader `(y + 1, y)` is served, which step G13's D1 had to bind first.

## 4. G14.2: evidence without unknowns

- **The cause was not the empty context.** A program that makes no choice, binds no unknown and posts no atom takes no supply: its lift is `Nat → V`, not `Nat → Supply → V`. Monotonicity, goodness, typing, legality, the bound on alternatives and the keys were all proved for the lifted function. Only the last step, from the function to the query's `q.R`, `q.good` and `q.keyCons`, is made for a lift with a supply alone.
- `#logic_derive_claims`, `#logic_graph_sound` and `#logic_graph_covers` now make that step when they are asked (`emitNoSupplyEvidence`). The statements are those of any query, about the program `fun n _ => q.L n`, so everything after it is the ordinary route.
- `failed` has all four claims and no result: `none_finds_nothing` proves that the search represents nothing, at any schedule.

## 5. G14.3: the four refusals

- The words are the brief's, and `#logic_pair_source` and `#logic_graph` say the same. "a pair below a choice" stays in front of the second, since older tests and documents call it that.
- **T6.** The mutant claims that a field that fails is an arbitrary number, and its proof is refused. `demandOne_no_pair` proves that the claim is false.
- **A finding while writing the mutant.** Its first version left the runtime term as it was, and the proof went through. It was no mutant: the source reads `⊥`, the runtime term fails, and the two agree. So a field that fails could be served by the present readers with a graph that is empty. I kept it refused, as Y5 decides.

## 6. G14.4: the public numbers

Step A8 completed both rows (an unread unknown keeps the hole its program allocates), so nothing was left to do. The table pins them.

## 7. Older pins that moved

`V11Tests`, `PairEnvGenTests` and `G10Choice`: the words of the refusal of a pair below a choice, in six places. `G12Table`: the six rows and the notes. No other test changed, so the queries of earlier steps are served as before (acceptance criterion 3).

## 8. Deviations and choices

- **D1. `Cleap/Meta/PairGen.lean` changed**, which the brief allows with notice: the evidence step and the claims' program. `Cleap/Meta/PairEnvEmit.lean`, which the brief doesn't name, holds the pair rule's emitter, and G14.1 is there.
- **D2 (Y4).** The evidence is emitted when claims or a graph's proofs are asked for, not by the root generators when a program is defined. That would have been in `Evidence.lean`, `Goodness.lean` and `Keys.lean`, near the root and beside step P23, and would have added declarations to every earlier program without a supply. One trace of it: `#logic_keys q` still says that such a query needs no key consistency, which is true, while `q.keyCons` exists after a request.
- **D3.** Files outside the brief's list: the inventory's entries, `scripts/checks.d/100-E9-test-options.sh` and row CT2 of `doc/CHECKS.md` for the mutant option, and the older tests of section 7.
- **C1.** An atom over a numeral and an unknown stays refused, with the message it had.

## 9. Proposals

- **P1. Serve a `match` on a free pair before a guard.** It is the one refusal of the four that ordinary programs meet. The choice has one alternative, so it can be read as the opening of the pair, which the readers already do for a projection in a field (step G8.1). A real choice before a pair is a second, separate case.
- **P2. Read an atom on number bindings without a pair.** The operand reader is there (step G7); what is missing is the case with no pair among the operands. It would also take the numerals of this step as operands beside unknowns.
- **P3. A field that fails, and a pair of which nothing is left,** could be given their empty graphs cheaply (section 5). No program asks for it.
