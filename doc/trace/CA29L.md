# Step CA29L: smaller peak memory for a page (27 December)

Source: the brief CA29L in `doc/TASK-AGDA-CA29.md` (#1148), over CA28R (#1102) and `Saved.Funded` (#1026). Base `b19ded70933e805712f383c5b68402905aaaf960`. Report `doc/reports/REPORT-CA29L.md`. New files only: `agda/clients/CA29L/`, `agda/test/refused/CA29L/`, `agda/ca29l/`, `agda/caf3/inventory/CA29L.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. A page by bounded chunks | `Page.in-chunks`, for any of the ways | `Controls.one-by-one`, `two-by-two`, `by-fives`; `run.py check`, part 1 |
| R2. Delivery stays atomic | A reply is made by one constructor, after the decision | `Right.returning-is`, `measuring-is`; `run.py check`, parts 1 and 2 |
| R3. The exact checkpoint after a rejection | `Page.keeping`, `back-at`, `decided` | `Right.kept-exactly`, `same-text`, `comes-back`, `as-if-kept`, `measuring-covered`; `StillReady` refused |
| R4. Do earlier chunks defeat the memory goal? | | `run.py check`, `memory`; `agda/ca29l/recorded/` |
| R5. Two passes, both charged, with enough allowance before delivery | `Page.measuring`, `half`, `second` | `Right.measuring-covered`, `as-with-half`; `ChargedOnce` refused; `run.py check`, part 3 |
| R6. An oversized last answer | | `Controls.long-by-whole`, `long-by-chunks`, `long-returned` |
| R7. A shorter later checkpoint | The decision is at the end of the page | `Controls.shrinks`, `shorter-by-whole`, `shorter-by-chunks`, `shorter-twice`; `GivesUp` refused |
| R8. An exact fit | | `Controls.fits-twice`, `fits-returned`, and with one symbol less; `run.py check`, part 1 |
| R9. Unavoidable changes of the service | | Report, sections 1 and 6 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA29L/{Page,Compared,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA29L/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA28R.Program` |
| `ca29l/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA29L/*` | Refused, outside both | The core's | None |

`Page` imports no proof. Everything used is in the base, and CA29K isn't used. `run.py` uses the model of `ca28r/run.py` for the search, the numbers and the frames, and adds what each way does.

## Manual checks

`python3 agda/ca29l/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca29l/recorded/` has the measurements. No time is a threshold. One check bounds live data: over 50 MB with the search kept, and at most 8 without, for a page of 50,000.

## Decisions, and what was rejected

**The state is CA28R's (R2, R3).** Each way is another `handle` for the same sessions, so its text, opening and accounts are used as they are.

**After a notice `returning` leaves the search suspended,** and doesn't replay at once. The caller may want to store the text and stop, and then no replay is needed.

**Without the credit for a replay `returning` keeps the search.** Otherwise a notice could leave a search that can't go on within its credit. So the memory is bounded only while there is credit.

**`measuring` gives each time half of the allowance (R5).** To use more than half for the first time could leave too little for the second, after the replay was paid.

**Giving up as soon as a chunk doesn't fit was rejected (R7).** Later texts can be shorter. A bound that no later text could undercut would allow it, but then the charge of a withheld page depends on the size of the chunks.

**The replay of `measuring` is one request,** and its charge is the number, without a look at the reply.

## Left open

That chunks add up to the whole page isn't proved. No way is offered in Saved. A store that keeps paths and not trees wasn't tried.
