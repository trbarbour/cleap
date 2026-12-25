# Report: step REP12 (which differences in site numbers are harmless?)

24 December 2026 · Claude for Timothy Barbour · Brief: [REP12](../TASK-LEAN-PARALLEL-478.md#rep12) · New modules `Cleap/Bridge/REP12Moved.lean`, `REP12Sites.lean` · Tests `Cleap/Tests/REP12Sites.lean` · Trace `doc/trace/REP12.md` · Base `b3d205366e05fb6bdd29e8cdbfbea76871676dc2`

## 1. Answer

**A difference is harmless when one fixed pairing of the sites, one to one, relates every run.** The pairing is computed from the program and its two numberings, before any level, decision or answer.

**The difference that a choice-free call makes is always harmless.** Step C6 numbers every use of code. The generator numbers only a use whose code takes a supply. For every closed term of C6's language and at every level, the program numbered in the generator's way follows the term along that pairing, and the pairing keeps the order of the sites (`follows_skipping`, `skipping_increasing`). No premise is needed.

| Difference | Harmless? | Smallest example |
| --- | --- | --- |
| Numbers shifted, a gap, a pure call skipped | yes, and the order is kept | `gap`, `hBefore` |
| Two live sites exchanged | yes, one to one, but the order isn't kept | `swapped` |
| The number of an unused choice changed | yes in the two examples, even to the number of a live one | `shifted_follows`, `clash_follows` |
| Two fresh calls joined | **no**: a decision is lost | `joined_none` |
| A shared choice split | **no**: a decision is added | `split_none` |
| Two choices that exclude each other joined | **no**, though every run gives the right value | `fork_none` |

The last row is why a renaming may not be chosen for each run. Every list of alternatives gives the same value and leaves the same input, and each run has its own renaming. No single one exists.

**`Follows` and its commands are unchanged.** Equality is the special case: `Follows o t e n ↔ FollowsBy Literal o t e n` (`follows_iff`).

## 2. The definitions

| Name | What it is |
| --- | --- |
| `Plan e` | a numbering of `e`: a number for each choice, and a number or none for each use of code |
| `numbered`, `skipping` | the numbers of step C6, and those of the generator |
| `sites e p q` | the pairing: a finite list of pairs of paths, one for each choice that can run, below the uses that lead to it |
| `Distinct` | no path twice, on either side; decided by the kernel |
| `Increasing` | from entry to entry both paths increase |
| `Maps ρ D D'` | the same decisions in the same order, at paired identities |
| `FollowsBy ρ o t e n` | at each map that the search reaches, and its translation, both ask for paired identities, or both end in the same way |

**Order.** `Before p q` compares two paths at the outermost number where they part. `Increasing.keeps`: of two sites, one is before the other by one numbering if and only if it is by the other.

**Suffixes.** `sites_under`: the pairing below two supplies is the pairing at the root with the two suffixes appended. So one table for a piece of code serves each of its calls.

**An unmapped demand.** `partner` and `moveMap` give `none`. `FollowsBy` then fails: `short_not` has a one-to-one list that lacks a live site, and is refuted. For the pairing of a term this can't happen: `moveMap_reached` says that each map that the search reaches is translated.

**Levels.** `sites` has no level among its arguments, so one list serves every level.

## 3. What is proved

For every closed term, every numbering with a `Distinct` list, and every level:

| Theorem | Says |
| --- | --- |
| `trP_moved` | the two translations have the same shape, with paired identities. It holds for open terms, and without `Distinct` |
| `Moved.step` | one demanded step: at paired maps both ask for paired identities, or both end alike. In the proof that the search follows, only this step needs one-to-one |
| `followsBy_sites` | the whole search follows |
| `FollowsBy.run` | for **every** list of alternatives: the same value, the same alternatives left and the same events; or both wait, at paired identities |
| `FollowsBy.run_places` | the same with places in the text, for a place table that agrees with the pairing |
| `movedReading` | answers and traces correspond one to one |

`exists_relation` is the exact boundary. A one-to-one relation exists if and only if two things hold:

1. Every list of alternatives gives the same value and the same rest, or makes both wait.
2. The identities waited for pair up one to one **over all lists together**.

It says when a relation exists. It is no way to find one, because its second condition is read off the runs.

## 4. Evidence: generated queries

For each program the places and the pairing were written by hand before the command that reads the text. Paths have the innermost number first.

| Program | Case | Generator / C6 | Literal `Follows` |
| --- | --- | --- | --- |
| `hBefore` | helper before a choice | `[0]` / `[1]` | refuted |
| `hAfter` | helper after it | `[0]` / `[0]` | proved |
| `hOne` | helper in one field | `[0]` / `[1]`, `[1]` / `[2]` | refuted |
| `hAlloc` | a helper that makes a choice | `[0,0]` / `[0,0]`, `[1]` / `[1]` | proved |
| `hShared` | a shared choice, read twice | `[0]` / `[1]` | refuted |
| `hTwo` | two fresh calls, a pure one between | `[0,0]` / `[0,0]`, `[0,1]` / `[0,2]` | refuted |
| `hDeep` | below another call | `[0,0]` / `[1,1]` | refuted |
| `hQuiet` | a helper whose choice never runs | `[0,0]` / `[0,0]`, `[1]` / `[1]` | proved |

- `h…_runs`: every level and every list of alternatives, with the places of the hand-written table. Proved.
- `h…_not`, `h…_literal`: the literal column, at every level. Proved, and `#logic_follows` gives the same verdicts.
- `decided` and `waitsFor`: the decisions of single runs, read off the generated query. Computed by the kernel at level 0, so a finite check.

`hQuiet` shows what "choice-free" has to mean. The generator hands out a number when the **text** of the helper has a choice, whether it runs or not.

## 5. Evidence: altered numberings

"Skipping" is equality with a reference that leaves pure calls out.

| Case | Literal | Skipping | Keeps order | One to one |
| --- | --- | --- | --- | --- |
| `hBefore`, `hDeep`: a pure call before a choice | no | yes | yes | yes |
| `gap`: 3 and 7 for 0 and 1 | no | no | yes | yes |
| `swapped`: 1 and 0 for 0 and 1 | no | no | **no** | yes |
| `hBefore` with step C6's own numbers | yes | **no** | yes | yes |
| `idle`: an unused choice numbered 9 (`shifted`) | no | no | no | yes |
| `joined`: two fresh calls | no | no | no | no |
| `forkJoined`: two branches | no | no | no | no |
| `clash`: an unused choice with the number of a live one | no | no | no | **no, though harmless** |

What each relation erases:

- **Literal equality** erases nothing.
- **Skipping** erases the numbers of pure calls and only those. It isn't weaker than literal equality: it moves the reference, so it refuses step C6's own numbers after a pure call.
- **Keeping the order** accepts whatever those two accept in these examples, and erases any gap.
- **One to one** erases the order too. By `Increasing.distinct` it accepts everything that keeps the order.
- **None** erases a join or a split.

Refuted for **every** relation, one to one or not: joined calls, a shared choice split or a fresh pair merged (`joined_none`, `split_none`, `merged_none`), and `false <|> true` against `true <|> false` (`turned_none`), which have the same answers with the same counts.

**A renaming doesn't excuse a wrong place.** With the exchanged numbers, only the exchanged place table is accepted (`keepsPlaces`).

## 6. Limits

- **`Distinct` is enough, and not necessary.** It counts choices that never run, so it refuses `clash`, where the smaller list `[([0], [1])]` works (`clash_follows`). The generator's numbering never meets this case.
- **The language is C6's**: bits, pairs, `if`, choice, `let` of values and of code. No unknowns, no recursion.
- **That the generator numbers as `skipping` says** is proved for the eight queries, each by `rfl` at every level. It isn't a theorem about the generator.
- **Trusted:** the reader of REP7 for the term of each text, and the tables written by hand.
- **No command uses this.** `#logic_follows` still refuses a query with a pure call before a choice.

## 7. Design choices that could have gone otherwise

- **Numberings beside one term, and not two terms.** Then sites are paired by their occurrence in the text, and no search for a pairing is needed.
- **A finite list, and not a function on identities.** It can be compared with a table written by hand, and `Distinct` is decided at compile time.
- **The relation as a parameter of the statement, and not `∃ ρ`.** A theorem names its relation, so a reader sees what it was given. The existential is used only for the boundary.

## 8. Proposal

Let the literal commands accept a pure call, by proving `FollowsBy` along `sitesOf e (skipping …)` and reporting the pairing beside the result. The proof is `follows_skipping` and one `rfl`. The literal statement stays the first choice, since it is stronger. That changes a command, so it needs a task of its own. No change for production.

## 9. Commands and outcomes

Lean 4.36.0, four cores, on the base plus this step, with the new files added to git.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1930 jobs, no warning |
| `lake test` | passed: 38,549 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage --repin`, then `lake exe coverage` | 3 new pin files, none changed; then passed: 37,736 pairs in 799 modules |
| `lake exe inventory` | passed: 860 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `python3 scripts/value_readers.py`, `scripts/import-bounds.py`, `scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a` | passed (11 files) |

Left to CI: groups `b` and `c` of `scripts/test-checks.sh`, the integration scripts' self-tests and `mypy`. This step doesn't change those scripts.

**Shared files**, all additions: `CleapTests.lean`, `Audit/Library.lean`, `Audit/InventoryExamples.lean`, `Cleap/Bridge/AuditAllImports.lean`, `Cleap/Bridge/E3CompanyV5.lean`, `E3CompanyV7.lean`, and an import in `Cleap/Bridge/E9Tests.lean`, whose check wants to see every bridge module.
