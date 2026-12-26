# Step CA22G: the k-th successful completion (26 December)

Source: `doc/TASK-AGDA-CA22.md`, CA22G. Report `doc/reports/REPORT-CA22G.md`. Base `cf83846ae29528ce7e2e739ab03a8aba67974fe8`. New files only, under `agda/clients/CA22G/`, `agda/test/refused/CA22G/` and `agda/ca22g/`, and the step's own `agda/caf3/inventory/CA22G.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a CA21 selector or count, a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Use `Ends.ends` and CA18D's `need` | `Success.pick` on `ends`; `ladder` of the number of open keys | Imports; `Exact.weight-size` |
| Success weights | `Exact.weight`, and lost and halted ends skipped | `weight-size`; `mixed-three` |
| Select an assignment, an occurrence and a result | `Success.selected`: row, route, answer's number, result | `Exact.occurrence`, about `Kics.Runtime.search` |
| In the successful subsequence of by-path | `Exact.subsequence` | Accepted for all covered trees |
| List indexing | `select-list`, `select-row` | Accepted for all numbers; `run.py` |
| Exact out-of-range refusal | `served`, `refused-past` | `mixed-three`; two numbers past each end in `run.py` |
| An inverse for successful rows under coverage | `ranked`, `rank-select`, `select-rank`, `has-rank`, `rank-succeeds` | `mixed-ranks`; `run.py`, engine `b`; `uncovered` shows the condition |
| Unequal branch counts, zero winning rows | `mixed-three`, `none-wins` | By computation |
| Aliases, stops | `repeated`, `stopped` | By computation; `RankOfHalted` |
| Two equal answers with different positions | `four-sevens` | By computation; 1,595 queries in `run.py` |
| Break a selector that assumes equal half sizes | `Controls.by-halves` | `not-halves`, `EqualHalves`; `run.py`, engine `h` |
| First and late selection with many unused keys | `run.py`'s `comb`, `measure` | `recorded.txt`, `times.txt`, `raw.csv` |

## Audit of the roots

`CA22G.Success`, `CA22G.Exact` and `CA22G.Controls`, each at `clients/CA22G/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA22G.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca22g/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA22G/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**A pass over the ends, not a descent with counts at each split.** The number of successes below a split isn't known without visiting its ends. The list `ends` is lazy, so the pass stops at the end that is wanted.

**The bits of a number, not one block size for each key.** CA18D's `by-key` already says that the rows of a block are the bit rows of the open keys, spread over the positions. So the open keys are found once for each end, and the powers of two are made once.

**An occurrence is the answer's number.** It is what a caller of the runtime can use. The route tells two equal answers apart as well.

**The theorem on indexing has no coverage.** Only what compares rows of different paths needs it.

## Left open

An index of the open keys that is kept up to date. Skipping whole subtrees without a success.
