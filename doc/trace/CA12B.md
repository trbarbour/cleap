# Step CA12B: failing paths and the end of a search (24 December)

Source: `doc/TASK-AGDA-AFTER-488.md`, CA12B; `doc/REVIEW-AGDA-THROUGH-488.md` (PR 502). Report `doc/reports/REPORT-CA12B.md`. Starting commit `358a91a185df26274b9823186eb7c33230a65e7b`. New files only, under `agda/clients/CA12B/`, `agda/test/refused/CA12B/` and `agda/ca12b/`. The runtime, earlier steps' modules, `check.sh`, `ci.yml` and the pin are unchanged. Nothing comes from an open pull request.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Terminal paths that end in a value or in failure, from any initial decisions | `Paths.Terminal`, `end`, `fresh`, `asked` | `Controls.before`, `met-again`; refused `DecidedSide`, `PaidTwice`; 120 random trees in `thresholds.py` |
| Successful paths related to derivations | `successes`, `fresh-price`, `price-fresh` | Accepted |
| `need` is the maximum over reachable paths: the bound | `Greatest.fresh≤need` | Accepted |
| A path that attains it, in an all-failure tree too | `deepest`, `deepest-need` | `barren-deepest`; refused `MissedAtEnough` |
| Structural recursion, no completed answer list | `most`, by recursion on the tree | Accepted without a termination pragma; `--safe` |
| A sufficient and necessary condition for the greatest successful price | `Threshold.sufficient`, `necessary`; `compared→within`, `within→compared`; `matched→within`, `within→matched` | `even-finishing`, `prices-fail`; refused `PaidIsNotFinished` |
| The empty convention | 0: `orZero`, `barren-finishing`, `barren-finishing⁻` | `root-finishing`, `no-convention`; refused `EmptyIsNotZero` |
| A checked witness when a budget misses a path | `Diagnosis.Missed`, `missed→cut`, `covered-or-missed`, `diagnose` | `beside-shown`; refused `MissedAtEnough`, `SuccessIsNoFailure` |
| An unreachable expensive branch below a decided key | `below-numbers`, `before`, `expensive-numbers` | By `refl` |
| A root failure | `root-numbers`, `root-finishing` | By `refl` |
| A success beside two deeper failures | `beside-numbers`, `beside-complete` | By `refl` |
| Small thresholds compared with Runtime | `beside-0` to `beside-2`, `below-0`, `below-1`, `barren-1`, `barren-2`; `thresholds.py` | 1,076 equations |
| Scheduler and source syntax untouched | No shared file is changed | The diff |

## Roots and audit classes

All five modules are verified core, by `agda/caf2/run.sh roots`. Effective options: `--safe --cubical-compatible` from each module's first line, with `--safe -W error` from the library file.

| Path | Module | Class |
| --- | --- | --- |
| `agda/clients/CA12B/Paths.agda` | `CA12B.Paths` | Verified core |
| `agda/clients/CA12B/Greatest.agda` | `CA12B.Greatest` | Verified core |
| `agda/clients/CA12B/Threshold.agda` | `CA12B.Threshold` | Verified core |
| `agda/clients/CA12B/Diagnosis.agda` | `CA12B.Diagnosis` | Verified core |
| `agda/clients/CA12B/Controls.agda` | `CA12B.Controls` | Verified core |

Each reaches the same eight builtin modules: `Agda.Builtin.Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma` and `Unit`, and `Agda.Primitive`. Of the pilot they reach `Kics.Base`, `Kics.Bag`, `Kics.Runtime`, `CA10B.Provider`, `CA10B.Reader`, `CA10E.Budgets`, `CA10E.Fuel` and `CA11E.Price`, all on the starting commit.

Outside both classes: the six files under `agda/test/refused/CA12B/`, which must be refused, and the modules that `thresholds.py` writes into its temporary copy, which are tests that nothing imports. There is no executable support and no program with input and output.

## Decisions, and what was rejected

**Paths are a type computed by recursion, like `Derivation`.** An inductive family of paths would be matched at indices, which the core's options make awkward. A list of all paths would be the enumeration that the brief excludes.

**`need` isn't redefined.** The theorem is about CA10E's function. `most` is a second one, for any kind of end, so that the success, the failure and the whole tree share one proof.

**The empty case is `nothing` first, and 0 only at the comparison.** With 0 from the start a client couldn't tell "no success" from "a success for free".

**The threshold is stated by what `Runtime.search` reports**, and not as an equation with `need`. That both are the same is a theorem (`finishing-need`).

**The verdict on failures carries the correspondence.** A flag "the list is complete" would have to be believed.

**The deepest path is the witness, and of two equally deep ones the right one.** The first path that the search drops would be another choice. It would explain where the search stopped, but not how much fuel the tree needs.

**The comparison lists whole paths and filters them.** Following Agda's recursion again in Python would repeat a mistake in it.

## Left open

Failing paths of a source program, with a counterpart to CA8's reading of derivations. A bounded search that knows that its deferred parts only fail.
