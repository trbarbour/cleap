# Report: step REP17 (can a generated `match` inspect the constructor without demanding either field?)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-PARALLEL-501.md`, REP17 · Started from `fc30442`, the fixed baseline · New module `Cleap/Bridge/REP17Constructor.lean` · Tests `Cleap/Tests/REP17Constructor.lean` · Trace `doc/trace/REP17.md`

## 1. Answer

**Yes.** For `match e with | (_, _) => false` the generator writes a function that takes the pair apart and touches neither field. A choice between two pairs is asked for, and a choice inside a field isn't.

**Such a program is step REP9's constructor test**, at every level. `SeenFollows.report_eq` gives the same value, events with their places, alternatives left, and waiting place as the run of `seen e`. The premises are explicit: the five equations of the generated function, a known pair, constructors exposed in step, and a table of places.

**A variable pattern is another program.** `match e with | _ => false` is lifted to the constant `false` and demands nothing. That is right, since `_` takes nothing apart. Ordinary Lean can't tell the two apart: as functions on pairs they are equal by computation (`same_in_lean`). So the difference is only in the text, and a generator that simplified up to such equality would lose it.

**Following a term as a whole pair isn't enough.** `let x := coin; (x, x)` follows the term `(false, false) <|> (true, true)` as a whole, at every level. Under the generated test it doesn't (`follows_not_enough`).

**Axioms.** `propext` and `Quot.sound` at most. Pinned.

## 2. What the generator does with each way of writing it

| Written | Lifted | Demand of the constructor |
| --- | --- | --- |
| `match e with \| (_, _) => false` | `q.M1.L` on `e` | kept (`diagQ`, `pairsQ`, `fieldQ`, `nestQ`) |
| The same with named fields that aren't used, with `⟨_, _⟩`, by `let (_, _) := p`, by `have ⟨_, _⟩ := e`, or by `fun (_, _) => false` | the same | kept |
| `match e with \| _ => false`, or `let _ := e; false` | the constant | **none** (`wildQ`) |
| `Prod.casesOn` written out | refused by the generator | |

The first and third row are checked in the tests, `wildQ` by its text and by an equation. The others are observations of the generator's output on this baseline, and not kept as tests.

## 3. The theorem

`Tests m` is REP3's `Reads (fun _ _ => false) m`: one equation each for a written pair, a choice, a guard, a failure and a cut. For the actual functions all five hold by computation at zero and at a successor (`diag_tests` and the others; `fail_case`, `cut_case`, `guard_case`, `choice_case`).

| Step | Theorem | Premises |
| --- | --- | --- |
| One map | `seen_step` | `Tests m`, both pairs known, constructors exposed in step at `D` |
| The premise is exact | `seen_step_iff` | the first two |
| All maps of a search | `SeenFollows t e n`, by `seenFollows_of_eq` | `Tests m`, and `q.L` is `m` on the translation of `e`, by computation |
| Rounds, at any node budget | `SeenFollows.sameRun`, `round_level` | |
| **A list of alternatives, in the words of the source** | `SeenFollows.report_eq` | `SeenFollows t e n`, and `Covers P e n` |
| The table premise is exact | `SeenFollows.report_iff` | `SeenFollows t e n` |
| **Two generated programs** | `seen_iff`: equal reports iff the sources agree for `seen` | the two premises for each program |
| Its place in REP9's theorem | `five_with_report` | the other four tests are premises about the sources |

**The report** is computed from the generated program alone. `trail` asks the program's own probe at one map, takes the next alternative, and asks again at the next map. `report P` names the decisions by the table `P`.

**The table is supplied**, and written by hand in the tests. `Covers P e n` asks for the right places of the choices that the constructor meets. For the diagonal, the empty table is enough. A table that lacks a place that is needed gives no report (`missing`), and a table of another program fails (`wrong_table`).

**No term of step C6 is used for the observer.** REP5 proves that none exists (`seen_not_definable`). The pair is a C6 term, and the test around it is REP9's `STm.seen`.

## 4. The examples

Every row is for every level and, for reports, for every list of alternatives.

| Query | Waits at | Uses | Leaves | Rounds |
| --- | --- | --- | --- | --- |
| `diagQ`: `let x := coin; (x, x)` | | nothing | all | 1 node, 1 answer, no flag |
| `fieldQ`: `(false <\|> true, false)` | | nothing | all, also the one that the field would use | 1 node, 1 answer, no flag |
| `pairsQ`: a choice between two pairs | place 1 | one | the rest | 3 nodes, 2 answers. One node: none, budget flag. Two nodes: one, budget flag |
| `nestQ`: the same, with a choice in a field of each | place 1 | one | the rest | not computed |

`pairsQ` and `nestQ` number their outer choices 0 and 2. With their own tables their reports are equal, and `seen_iff` gives agreement of the sources (`pairs_nest`). `diagQ` and `pairsQ` are told apart (`diag_pairs`).

**Same value, other demands.** All of these return `false` and nothing else.

| Program | Difference | Theorem |
| --- | --- | --- |
| `wildQ`, a constant | asks for nothing where `pairsQ` waits | `wild_report`, `wild_refuted` for every level |
| `readQ`, which reads the first field and drops it | waits for the choice that `fieldQ` ignores. With one node it has no answer | `read_refuted` for every level; `read_report` computed at levels 0 and 1 |

**A pair whose constructor is there already hides a wrong function.** On `fieldQ`'s pair the constant and the test are in step at every map (`constant_hidden`). Only a choice, a failure or a cut above the constructor shows the difference (`constant_not_tests`).

**An unknown pair is excluded.** `freeQ` matches on `free`. At level zero it asks for the pair and is then cut: two nodes, no answer, narrowing flag. From level one on it has one answer (`free_zero`, `free_succ`, `free_rounds`). So the level is visible there, and `Known` can't be dropped from the level-free statements. No closed C6 term gives an unknown pair.

## 5. What is needed to lift the five-test theorem

This step proves one of the five observers. For the others I assume nothing. Still needed:

1. **The four other observers as generated queries**, each with its own proof: the whole pair, `p.1`, `p.2`, and the second bit before the first. `Follows` (REP2, REP6) covers many such queries, at maps of a search.
2. **A report for them.** `trail` is general, and `report` reads bits only. It needs values of pairs, and the step from `Follows` to outcomes. The proof here should carry over, because `run_sim` does for whole values what `seen_run` does for the constructor.
3. **A table for each query.** The five number their choices separately. Each table must cover what its own observer meets.
4. **One pair program behind all five.** The five queries each contain their own copy of the pair. A command would have to check that these copies are one source text, by name or by syntax.
5. **Compared programs with a constructor test inside.** `five_iff` allows them, and here the pair is a C6 term. The translation has no clause for `seen`.
6. **Generated clients.** `five_iff` speaks of all source clients. That a generated client around a generated pair does what the source client does is a further theorem.

A command for the written pattern `(_, _)` would need the equations by `rfl` at two levels, one equation by computation, and a name check for the function. The kernel compares bodies, so it can't say which function was meant.

## 6. Trust and limits

* **Trusted**: the kernel, the terms with their labels, the tables, REP9's evaluator as the meaning of `seen`, and `Normalize.probe` as what the search asks.
* That a term is the written program isn't checked here. REP8's reader refuses an arm that is a constant.
* One `match` on a pair with one arm that is the literal `false`. A continuation after the test isn't covered.
* **Finite**: `read_report`, and the rows of section 2 that aren't in the tests. Rounds are computed at level zero and carried to every level by a theorem. All else is proved for every level.

**Differences from the brief.** None. REP11 (PR 494, open) isn't used.

## 7. Acceptance

| Item | Declaration |
| --- | --- |
| 1. A real query, compared with a constant | `pairsQ`, `wildQ`; the check of the lifted text; `same_in_lean` |
| 2. Equations at zero and successor; one map; bridge with an independent table | `pairs_tests`, the `_case` theorems; `seen_step_iff`; `report_eq`, `Covers` |
| 3. Diagonal, ignored field, choice of pairs, unknown at zero | `diag_report`, `field_report`, `pairs_report`, `nest_report`, `free_rounds` |
| 3. Budgets, unused input, wrong function | `diag_round`, `pairs_cut`; the lists left in the reports; `read_refuted`, `wild_refuted` |
| 4. One observer with explicit premises, and what remains | `seen_iff`; section 5 |

## 8. Commands and outcomes

Lean 4.36.0, four cores, 24 December, on `fc30442` plus this step.

| Command | Outcome |
| --- | --- |
| `LEAN_ABORT_ON_PANIC=1 lake build --wfail` | passed, 1972 jobs |
| `lake build --no-build --wfail` | passed |
| `lake test` | passed: 39,761 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage` | passed after `--repin` added two files: 38,578 pairs in 820 modules, 622 pin files agree |
| `lake exe inventory` | passed: 881 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `python3 scripts/gen-e3-company.py --check`, `python3 scripts/value_readers.py` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed |

The step adds no command, so it has no registration or rollback fixture. Left to CI: the self-tests of the integration scripts and `mypy`, and the build on the current `main`.
