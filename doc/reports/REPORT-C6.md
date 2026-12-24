# Report: step C6 (from the choices that a source demands to the count)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-C6.md` · New modules `Cleap/Source/Trace.lean` and `Cleap/Bridge/TraceTranslation.lean`, `TraceWalk.lean`, `TraceSim.lean`, `TraceCount.lean`, `TraceValues.lean` · Tests `Cleap/Tests/TraceCount.lean`, `Cleap/Tests/CountDerivations.lean`, `Cleap/Bridge/E6Tests.lean` · Trace `doc/trace/C6.md`

## 1. Answer

**For the small language, a count is the number of ways in which the program can choose.** This is a theorem for every program of the language, with no hypothesis on the program. No counterexample was found. C6.1 to C6.4 are complete and T1 to T10 pass. `Search.lean`, `Capsule.lean` and every answer are unchanged.

| Part | What is proved | Theorem |
| --- | --- | --- |
| C6.1 | The owners of numbers, booleans and products provide the law that counts need; a type without it is refused for counts, by name | `instOpenSteps`; `requireOpenSteps` |
| C6.2 | A run is a function of the program and a list of alternatives. If the enumeration succeeds, it has every valid list, each once | `traces_mem`, `traces_nodup` |
| C6.3, K7 | In any environment, the evaluator's next event is the search's next open identity, at the same place and with the same alternative | `eval_sim` |
| C6.3, K8 | Traces of `v` and derivations of `v` are in one-to-one correspondence, by two functions inverse to each other; the places are kept | `toTrace_toDerivation`, `toDerivation_toTrace`, `events_places` |
| C6.3, K9 | The values with a trace are the values that the present source semantics derives | `trace_iff_derives` |
| C6.4 | If a search is exhaustive with ground answers, the count of `v` is the number of traces of `v` | `count_traces`, `count_howMany` |

**Axioms.** Theorems use at most `propext` and `Quot.sound`. The evaluator, the enumeration and the two functions of K8 (`derivationAt`, `altsOf`) use none. All pinned.

## 2. What it doesn't say

- **It isn't a theorem about the generator.** The translation is written for this step. It is parametric in the runtime, and with the generator's own types and functions in that place, eight generated programs equal it (`Cleap/Tests/TraceCount.lean`). Seven comparisons are `rfl`; the eighth, `if`, needs function extensionality over alternatives that agree by `rfl`. The three with a `match` are compared at one fuel level.
- **It doesn't say that a search ends.** The count theorem supposes an exhaustive search with ground answers. For the examples a `#guard` checks that one exists. That a budget exists for every program isn't proved, although nothing in the language recurs.
- **K5: that another order of demands gives the same number isn't proved.** The order here is a demand of the whole value from left to right.
- **Nothing on recursion, unknowns or constraints.** Q22 stays open for the surface language.

## 3. The shape of the proof (K10)

**Both ways were carried out, for different theorems.** K8 is proved in lockstep, K9 by fixed decisions.

I did not follow K10's order to the letter. I tried the fixed-decisions way for K8 on paper only, for `let` and pairs, and then wrote the lockstep proof in Lean. I wrote the other way in Lean afterwards, for K9, for all terms, including `let` and pairs.

**Why fixed decisions weren't kept for K8.** Fix a function that decides every identity. Each side then has one value, and comparing these is short, with no heap and no order of demands. But such a function isn't a derivation: many functions agree on what a program reads, and differ elsewhere. To count, one must say which identities each side reads, that they are the same ones, and in which order they go into the list. For a shared binding, that is the statement that the first demand decides and the later ones don't, which is the heap again. So the way that avoids the heap for values meets it for numbers.

**Where it is better.** For K9 no evaluator occurs in the argument, and `let` costs little: the parts of a program read regions that are apart, so their decisions can be put together. That is the argument of CA4B.

## 4. What the statement needed beyond K7

1. **Cells that are being computed.** While a cell runs, part of its region is decided and its result isn't there, so it satisfies neither side of K7's relation. Such cells are *busy*. Each cell has a rank, its fuel, and a computation demands only cells of a smaller rank, so it meets no busy one.
2. **What a computation leaves alone.** An identity outside its own region and those of the cells stays undecided (`Safe`). Without this, evaluating the first component of a pair could spoil the second.
3. **One level of fuel for the target.** The translation keeps its level fixed, as nothing recurs. The evaluator's fuel is the program's cost, computed from it, and it is enough (`run_not_stuck`).
4. **For K9, three claims in one induction**: that the value under fixed decisions is derivable, that every derivable value is below one of these, and that only the region matters. `letN` needs all three about its code.

## 5. The two errors that make up for each other (T2)

One pair of two choices is given one identity, and one shared choice an identity for each use. Alone, each is refused: 4 traces against 2, and 2 against 4 (`t2_apart`, `t2_shared`). Together they have the same eight lists of alternatives with the same values (`t2_together`).

**So a statement of numbers for whole programs holds for the wrong translation too, and this is proved** (`t2_unseen`). Two things exclude it: the places (`t2_places`), and the statement for each part in any environment. This confirms K7 and the brief's experiment.

The wrong translations are written as the right translations of two other programs, as in the brief's prototype, so no second translator had to be made.

## 6. What recursion would add

- **Fuel on both sides.** The cost of a program would no longer be computable from it, so the evaluator needs a fuel of its own that can run out, and the search a level that can cut. The statement becomes one about runs that finish: a trace at some fuel, a derivation at some level, and each stable as they grow. The library has the second (`HasDerivation.below`).
- **The rank of a cell.** It is now the fuel that the program's cost gives. With recursion a cell may demand itself, and the evaluator must report that as no value. The rank would be the fuel that is left, and the induction would go by it.
- **Identities.** `placeOf` follows an identity down through calls, one number for each. With recursion the path is unbounded, but still finite for each identity. I expect no new idea there.
- **The enumeration** is complete only up to a bound. The theorem on counts still holds where the search is exhaustive, since the derivations are then finitely many.

I expect the first two to be most of the work. None of this was tried.

## 7. Differences from the brief

- **The language separates two uses of a name**: `var` reads a shared binding and `call` runs named code. The prototype has one constructor for both. With two, the typing says which, and the translation needs no case on the environment.
- **Terms are typed by construction** (K2), so a run can't get stuck on a wrong form.
- **K6 asked for examples by definitional equality**; `if` is the exception named in section 2.
- **A bridge module without a command still has to be seen by the registration check.** `Cleap/Bridge/E9Tests.lean` therefore imports the new modules. They add no entry point.

## 8. What the two reviews of 24 December add (PR 418, K11 to K15)

The proof was written before these additions, and I checked it against them afterwards. **It meets all five, and nothing had to be redone.** What was missing was four tests, T7 to T10. One remark goes with K13.

| # | Met by | Where |
| --- | --- | --- |
| K11, a partial map of decisions related to the events so far | `Inv`: the map's decisions, with their places, are the events in order (`log`), and no identity occurs twice (`distinct`). A first demand extends both; a second read of a cell extends neither; named code gets a new number at each use. The regions of cells stay apart when the world grows (`apart`, `After`) | `Cleap/Bridge/TraceSim.lean` |
| K12, the trace is used up and nothing else is decided | `Valid` asks for an empty rest. `derivation_iff` makes a derivation the map of a reading that uses its list up, and that map holds what was demanded and nothing more | `TraceWalk.lean`, `TraceCount.lean`; T7 |
| K13, the next event in order | `eval_sim` is by steps, so it gives the order. K8 and `events_places` are about lists, not lists up to permutation | T7, `backwards` |
| K14, the law and its instance | In a client with a competing normalizer for `Bool.L` a count is refused, and the search runs | T9 |
| K15, budgets | Every statement about `count` supposes that the search was exhaustive | T8 |

**On K13.** The reviews' argument is the one of section 3: fixed decisions say which choices are read, and not the next one. Fixed decisions are used here for the values (K9) alone, so no second lemma on the order is needed.

**T10.** The fault exchanges the numbers of two choices. A replay by the same translation accepts it, with the right value for each list. The relation of the proof refuses it (`t10_refused`), and `mismatch` names the first wrong place: the source chooses at 1, and this translation at 2. For the two errors of section 5 it names the second event.

**T8.** At fuel 0 the pair with its failure first is exhausted and the other is cut; at fuel 1 both are exhausted. Neither has an answer.

## 9. For the next design round

- **P1. Q22, for the closed finite fragment, can be answered**: a count is the number of valid traces, as in `Cleap/Source/Trace.lean`. For the surface language it stays open.
- **P2. Before recursion**, decide whether the statement is wanted for the generator's output. The gap in section 2 between `tr` and the generator is closed only by examples. A check at generation time that a query's lift equals the translation of a term would close it for that query, and needs no new theory.
