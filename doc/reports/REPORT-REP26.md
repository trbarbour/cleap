# Report: step REP26 (can the five generated observations be bundled soundly?)

25 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-562.md`, REP26 · Started from `d99d0331b` · New modules `Cleap/Bridge/REP26Marked.lean`, `REP26Five.lean` · Tests `Cleap/Tests/REP26Five.lean` · Trace `doc/trace/REP26.md`

## 1. Answer

**Yes, for one closed pair of bits, and in both directions.** `Five e n` holds the four queries of step REP11 with their proofs, and a generated constructor test with its own equations, exposure premise and table. All five facts are about one term `e`. Two bundles are seen the same **if and only if** every client of the source language with the constructor test has the same outcomes on the two sources, with the pair shared or run at each use (`five_iff_clients`).

* **Rounds.** Five complete rounds on each side decide the same thing (`rounds_iff_clients`). Each round has its own completeness premise.
* **No common numbering.** The transfer needs only that each observation shows the outcomes of its test through its own table (`Shown.iff_clients`). A common term is one way to prove that.
* **The bundle is evidence of behaviour, and not of the written source** (section 5).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The missing lemma

Step REP17 left the constructor test with a relation and a report of its own, since no client of step C6's language is that test (`seen_not_definable`, step REP5). So REP11's theorems on rounds and REP20's on the index didn't apply to it.

**For each single pair there is a C6 term that does it.** REP9's `mark` puts a bit beside the fields of each pair. The first projection of the marked `e` is `seenTerm e`. Its translation **is** the reference's constructor test on the translation of `e`, as one value and at every level (`target_seenTerm`). The marks add no choice, so no number moves.

Two consequences:

* `SeenFollows t e n ↔ Follows … t (seenTerm e) n` (`seenFollows_iff`). All of REP11 and REP20 now holds for the fifth observation.
* REP17's table premise `Covers` is exactly that the program is seen, in REP11's sense, as REP9's test (`covers_iff_see`).

This doesn't contradict `seen_not_definable`. That theorem is about one client for all pairs, and `seenTerm e` is another term for each `e`.

## 3. Which language

| | Language |
| --- | --- |
| The two compared pairs `e`, `e'` | C6's terms (`Tm`), taken into the larger language by `up` |
| The clients | REP9's terms (`STm`): C6's language and the constructor test |
| The five tests | REP9's five. Four of them can be written in C6's language |

**So the compared terms and the clients don't inhabit the same language.** For clients of C6's language the four are enough (REP11). A compared pair with a constructor test **inside** isn't covered: the whole-pair query would have to follow a term of the larger language, and no generated program has a proof of that yet. Generated clients aren't covered either.

## 4. The cases of the brief

`inside` is `let x := coin; (x, x)`. `outside` is `(false, false) <|> (true, true)`. `late` is `outside` with an unused choice in front, so its choice has the number 1 instead of 0.

| Case | Result |
| --- | --- |
| `inside` against `outside` | four seen the same, the fifth differs, and so do the clients (`diagonal`) |
| `late` against `outside`, other numbers and tables | all five the same, so every client agrees (`late_same`, and from rounds alone `late_rounds`) |
| `outside`'s fifth replaced by `inside`'s | refused, by the index and by outcomes, with any table (`inside_refused`) |
| … by `late`'s | outcomes accept it (`late_fits`), the index refuses it (`late_not_indexed`). The transfer holds for the mixture (`lateShown_same`) |
| Wildcard, choice above the constructor | refused in three ways: the relation, the outcomes, the five equations (`wild_refused`) |
| Wildcard, constructor already there | **accepted** (`wildFive`) |
| Table without the place, or with a wrong one | refused, and visible at the first wait (`missing_place`, `wrong_place`) |
| Round with one node | two tests of different sources look the same. Five nodes and three tell them apart (`cut_round`) |

**When is a replaced fifth harmless?** Exactly when the two sources agree in the constructor test (`Fifth.fits_iff`). The index is stricter: it asks for the same identities too (`Fifth.follows_iff`).

**What a wrong table would prove** (`wrong_place_lies`). A lifted program has no places, so `outside`'s test is also a test of the same pair with the place 2. Read with one table on both sides, the two observations are the same and the sources differ. The premise `Covers` fails there.

**The two tables are separate premises** (`tables_apart`). For `inside` the empty table is right for the constructor test and wrong for the first projection. In the other direction there is no gap: a table with all places of the source covers its constructor.

## 5. Origin of the programs

Two bundles show why this needs a check of its own.

* `borrowedFive`: four queries generated from `inside` and the fifth from `outside` are a bundle for `outside`. Every claim it makes is true. No written pair has these five queries.
* `wildFive`: `match … with | _ => false` on `inside` is lifted to the constant `false`, and is accepted as the constructor test. The program's equation holds by computation with another query's function.

The text of the lifted query does tell the two patterns apart: a test uses a function of its own, and a wildcard uses none. The tests check this for the queries here. It is a finite check and not part of any theorem.

## 6. What follows

* **For REP11 and REP20 no change is needed.** The bundle uses `Queries` as it is.
* **A command could build the bundle** from one written pair: it would write the five queries, find the table, and check names as in step REP15. Only then would the origin be known. This is a design decision and isn't started here.
* **Still open from REPORT-REP17 section 5**: compared pairs with a constructor test inside, and generated clients.

**General theorems**: everything in the two bridge modules. **Finite controls**: the agreement of the named sources, from their runs up to a length at which all end, and the rounds that the kernel computes at level zero. **Trusted inputs**: the kernel, the hand-written terms and tables, the evaluators of C6 and REP9 as the meaning of a source, and `see` as what a client may see. **Not covered**: unknowns, arguments, recursion, failure and constraints, and pairs of other types.

## 7. Commands and outcomes

Lean 4.36.0, four cores, 25 December, on `d99d0331b` plus this step.

The imports, inventory lines and pins were kept apart until publication, by the rules of this round. The figures are for the step with them, on `d99d0331b`.

| Command | Outcome |
| --- | --- |
| `LEAN_ABORT_ON_PANIC=1 lake build --wfail` | passed, 2142 jobs |
| `lake build --no-build --wfail` | passed |
| `lake test` | passed: 41,665 declarations, no violations |
| `lake exe coverage`, after `--repin` | passed: 42,205 pairs in 905 modules, 655 pin files agree. This step adds two pin files, for the queries of its tests |
| `lake exe inventory` | passed: 966 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `python3 scripts/gen-e3-company.py --check`, `python3 scripts/value_readers.py` | passed |

Left to CI: the self-tests of the checks and of the integration scripts, and `mypy`.

Before publication the step was merged with `main` at `5d6c4c0`. Only `Audit/Library.lean` had to be joined by hand, and the generated lists were written again. All commands above passed again on the combined sources: 2164 jobs, 41,800 declarations, 42,205 pairs in 916 modules, 655 pin files, 977 modules.
