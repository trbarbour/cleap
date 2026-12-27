# Step CA28E: a cursor for a block's pages (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28E. Report `doc/reports/REPORT-CA28E.md`. Base `6e98e1c3dd945540de99df884d82dddcf21c889b`. New files only, under `agda/clients/CA28E/`, `agda/test/refused/CA28E/` and `agda/ca28e/`, and the step's own `agda/caf3/inventory/CA28E.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A cursor for CA26F's block page that advances the free digits in request order | `Cursor.next`, `serve`, `pages` | `serve-is`, `pages-are` |
| A suffix invariant, with sign changes and repeated positions | `advance` | `advance-is`, `stands-at`, `serve-winners`; `in-pages`, `chain-pages`, `twice-pages` |
| Concatenated pages equal one fresh page at the combined length | | `page-cut`, `pages-joined` |
| The impossible block, zero digits, a carry across all digits, a start beyond the last row | | `impossible`, `no-digit`, `all-turn`, `beyond` |
| Charge the initial solve once | the store is an argument | `recorded.txt`, column `tell` |
| Digit changes counted apart from materialising rows | `turn` against `row`; `advance` makes no row | `recorded.txt`; engine `k` |
| Smallest negative control and a passing neighbour | `stale`, `round` | `not-stale`, `not-round` and their neighbours |

## Audit of the roots

`CA28E.Cursor`, `CA28E.Exact` and `CA28E.Controls`, each at `clients/CA28E/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA28E.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca28e/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA28E/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The cursor holds the whole solution, not only the free digits.** Digits alone would turn faster, but then each served row works out all its copies. With the solution, a copy older than the changed digit stays.

**The invariant is one equation with `unrank`,** past the end included. So no separate condition says that a cursor is valid, and exhaustion needs no flag.

**Nothing after the last row, instead of a number that is compared with a bound.** No power of two is made.

**A page as a record whose second field is used by the next page.** The record is passed as an argument, so that a page isn't served twice in compiled code. The counts confirm it.

## Left open

Rows that share the older part with their neighbour. A proved bound for the digits turned. Several blocks.
