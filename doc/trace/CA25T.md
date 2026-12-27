# Step CA25T: a funded opening that declines what it can't pay (26 December)

Source: the brief CA25T in `doc/TASK-AGDA-CA25.md` (#927), after CA24O (#902) and CA24A (#876). Base `536194573db7f7808eca5092cff60a32b8a73e9d`. Report `doc/reports/REPORT-CA25T.md`. New files only: `agda/clients/CA25T/`, `agda/test/refused/CA25T/`, `agda/ca25t/`, `agda/caf3/inventory/CA25T.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The funded opening of CA24O with the decline rule of CA24A | `Opening.handle`, over `CA24O.Opening.Funded` and `CA24A.Declining.guarded` | Imports; neither is changed |
| R2. The rule is `while-able` | `Opening.handle` | `Right.decides`; `Controls.during` |
| R3. Deleting the declined moves recovers the funded history | `Right.history` | `Right.recovered`, `same-seen`, `same-charges`; `run.py check`, part 2 |
| R4. Texts stored later, too | | `Right.same-text`, `opens-again`, `still-stored`; `run.py check`, part 3 |
| R5. The remaining credit, too | | `Right.same-credit`, `accounts`, `never-more` |
| R6. The policy for the first limit, too | The opening is CA24O's own | `Right.first-kept`, `opens-again`; `Controls.by-the-text`, `one-replay` for both policies |
| R7. Reasons of refusals preserved | The opening is CA24O's own | `Right.judged-first`; `Controls.by-the-text`; `run.py check`, part 4; `DeclinedIsRefused` refused |
| R8. Credit for one replay, too little for the next move | | `Controls.one-replay`, `lost`; `SearchLost` refused |
| R9. The additive interface documented, Saved unchanged | Report, section 6 | No file of Saved is changed |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA25T/{Opening,Compared,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA25T/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA24O.Program` |
| `ca25t/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA25T/*` | Refused, outside both | The core's | None |

`Opening` and `Compared` import no proof. `run.py` uses `ca24o/run.py` for the transitions of a search, and through it the second implementation of the text.

## Manual checks

`python3 agda/ca25t/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca25t/recorded/` has the measurements. No threshold for time or memory is in any check.

## Decisions, and what was rejected

**Compose, don't rewrite (R1).** The opening is CA24O's and the guard is CA24A's. So all that is proved of either carries over, through one lemma for each part that is seen.

**Only `while-able` (R2).** With the brief's older rule a second move during a replay can still lose the search. `handle-by` takes any rule, for comparison.

**`declined` stays apart from the four verdicts (R7).** It names the number and the credit, so that a caller can say what is lacking.

**A move that costs nothing is declined as well.** If a caller moves and then asks for nothing, no credit would be spent (`Controls.careful`). The guard can't know that. The caller loses nothing by it.

## Left open

Whether Saved should offer this, and in which form. That is Tim's decision.
