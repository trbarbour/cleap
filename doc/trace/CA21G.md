# Step CA21G: the completion at a position (26 December)

Source: `doc/TASK-AGDA-CA21.md`, CA21G. Report `doc/reports/REPORT-CA21G.md`. Base `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`. New files only, under `agda/clients/CA21G/`, `agda/test/refused/CA21G/` and `agda/ca21g/`, and the step's own `agda/caf3/inventory/CA21G.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from another CA21 study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Zero-based selection in CA20C's by-path order | `Position.selected` | `Exact.select-row`, `select-list` |
| Inverse rank on consistent total rows | `Position.ranked` | `has-rank`, `TwoBitsOneKey` |
| No listing of the table | `Position` imports no list of rows | `run.py`: the solver is entered 0 times |
| Agreement with the actual list | `Exact.select-row` | Accepted for all covered trees and all numbers; `run.py` |
| Both round trips on their domains | `select-rank`, `rank-select`, `selected-consistent` | Accepted; `run.py` prints the rank of each selected row |
| Out-of-range refusal | `refused-past`, `served` | `three-places`, `wide-ends`; two positions past each end in `run.py` |
| Fate and route with the row | `Place`, `selected-fate` | `three-places`, `mixed-places` |
| Block sizes computed locally | `Position.block`, from the request and decisions at that split | `places-size`; `uncovered` shows the condition |
| All positions of the three-bit example | `three-places`, `three-ranks` | By computation |
| A repeated request, preset and unused keys, a halt | `repeated`, `preset`, `unused`, `mixed-places` | By computation |
| First and late selection on wide requests | `run.py`'s `wide` | Section 5 of the report; `wide-ends` |
| A lexicographic selector must fail | `lexicographic-at` | `not-lexicographic`, `LexicographicSelector`; `run.py`, engine `x` |

## Audit of the roots

`CA21G.Position`, `CA21G.Exact` and `CA21G.Controls`, each at `clients/CA21G/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA21G.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca21g/Main.agda` is the driver, with the study's only postulate, input and output. The files under `test/refused/CA21G/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The specification is `_!_` on the list,** for every number and not only for those in range. A statement for the range alone would leave the refusal unproved.

**The size of a side comes from the request, not from its ends.** Adding up the ends of the false side would need no coverage, and would walk that whole subtree.

**One range check, at the top.** Below it each number is in range by the comparison above it, so `place-at` is total and returns no `Maybe`.

**The rank tests consistency.** Without that a row with two bits for one key would get the rank of another row, and the round trip would be false.

**Injectivity comes from CA20C's `by-path-once`:** a list without repetition has each member at one position.

## Left open

Selection among the successes only. Times.
