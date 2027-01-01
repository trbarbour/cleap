# Step CA37M: which ends fit what was seen of a search (31 December)

Source: the brief CA37M in `doc/TASK-AGDA-CA37.md` (#1637), over CA36M (#1580). Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1`. Report `doc/reports/REPORT-CA37M.md`. New files only: `agda/clients/CA37M/`, `agda/test/refused/CA37M/`, `agda/ca37m/`, `agda/caf3/inventory/CA37M.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Feasible ends from the replies seen, from no decisions and for finite trees | `Places.possible`, `can-end` | `Fits.complete`, `sound`, `any-later`; `run.py check`, parts 1 and 2 |
| R2. Witnesses | | `Fits.sound`; `Searches.made`, `made-first`; `Controls.the-trees`, `two-answers` |
| R3. Or a finite refutation under an explicit bound | `Places.reached` | `Fits.refuted`; `Runs.few`; `run.py check`, part 4 |
| R4. The impossible end after two transitions | | `Controls.not-two`; `TwoEnds` refused |
| R5. An immediate answer, and a cut | | `Controls.answer-first`, `silent-first`, `gap`; `NoGap` refused |
| R6. A genuine observed end is apart from a guessed one | `Places.credit-to` | `Fits.credit-to-safe`; `Controls.no-such-end`, `wrong-guess` |
| R7. What the ends say of the least safe credit | `Places.credit` | `Fits.credit-safe`, `credit-least`, `credit-none`, `to-an-end`; `Desk.all-come`; `LessThanLeast` refused; `run.py check`, part 3 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA37M/{Places,Runs,Searches,Fits,Desk,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA37M/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA35M.Program` |
| `ca37m/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA37M/*` | Refused, outside both | The core's | None |

`Places` imports no proof.

## Manual checks

`python3 agda/ca37m/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca37m/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**Places, and not trees (R1).** To try all trees up to a size proves nothing for larger ones, and an end doesn't bound the size of the tree. The places are all that a transition depends on, and `Searches` proves it.

**All places that can be reached, and not one best way (R1).** One way that is always best would be faster. But which is best depends on the replies that come later: to open a choice early gives subtrees for answers, and these then have to be used up. No such rule was looked for further.

**The end as a distance from what was seen (R1).** So no end before the last reply can be asked for. `can-end-at` takes a number from the beginning, and refuses those.

**A tree is made backwards (R2).** Forwards one would have to know which choices of the tree come up when. `CA36M.Same.back` puts any trees into the places that are left, so one move at a time is enough.

**Replies that weren't kept are silent ones (R1).** An own kind of entry for them was planned. It isn't needed: an answer leads to places to which silence leads, too (`Runs.quieter`).

## Left open

How large a gap can be. A faster rule for large first limits.
