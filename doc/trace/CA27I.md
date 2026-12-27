# Step CA27I: a saved search whose whole output is bounded (27 December)

Source: the brief CA27I in `doc/TASK-AGDA-CA27.md` (#1016), after CA25T (#957). Base `d4b040b4e08da41f331411834f5893cb8300a5ec`. Report `doc/reports/REPORT-CA27I.md`. New files only: `agda/clients/CA27I/`, `agda/test/refused/CA27I/`, `agda/ca27i/`, `agda/caf3/inventory/CA27I.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Bound the output of CA25T's openings | `Bounded.Sending.handle`, `output` | `Right.within-room`, `never-longer`; `run.py check`, part 1, which counts what is printed |
| R2. Count the symbols of the text as they are encoded, and the replies by an explicit function | `Bounded.position`; the arguments `wire` and `notice`; `Wire.wire` | `Right.adds-up`; the model in `run.py` writes both by itself |
| R3. Room for the final text before a command is accepted, or a checked rollback | Both: `unless` and `settle` | `Right.can-store`, `opens-again`; `Controls.moved`; `NoRoomForText` refused |
| R4. A refused reply never moves the position past an answer that wasn't sent | `unless`, the clause for pages; `behind` | `Right.not-passed`, `same-search`, `one-search`, `position-told`; `AnswerPassed` refused; `run.py check`, part 3 |
| R5. Exact fit, one symbol short, a number that gains a digit, an empty page | | `Controls.exact`, `one-short`, `digit`, `digit-short`, `empty`, `empty-short`; `OneSymbolShort` refused; `run.py check`, parts 2 and 5 |
| R6. Replay credit stays separate | The credit is CA25T's | `Right.recovered`, `accounts` |
| R7. Same as CA25T with enough room | | `Right.agrees`; `run.py check`, part 2 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA27I/{Bounded,Wire,Compared,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA27I/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA25T.Program` |
| `ca27i/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA27I/*` | Refused, outside both | The core's | None |

`Bounded` imports no proof. `run.py` reads the transitions through `ca24o/run.py`, and through it uses the second implementation of the text. CA26H and CA26Q exist and weren't in main. Nothing here uses them.

## Manual checks

`python3 agda/ca27i/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca27i/recorded/` has the measurements. No time is a threshold. One check compares the live data of a replay with CA25T's.

## Decisions, and what was rejected

**Room for the text is never given away (R3).** Each reply is weighed together with the text that would follow it. Asking only whether the reply fits is simpler, and loses the place (`Compared.greedy`).

**A page is rolled back, other events aren't (R4, R6).** Work and moves have no answers, and don't change the number. Rolling them back would give their credit back too, though the work was made.

**The length of the text is computed, not bounded by a formula (R2).** It has a check number, so it can get shorter when the number grows. That also makes `agrees` ask for a bound over all positions on the way.

**The size is an argument (R2).** The theorems hold for every way of writing replies. The driver prints exactly the list of symbols that they are about, with no line ends.

**A mark that the search has been ready (R3).** Then the number is one of the search, and the text can be sent also during a later replay. Before that nobody knows, and the caller still has its own text.

**One clause for each event in `unless`.** A test on the event in an argument was moved behind the replay by GHC, and 168 MB stayed live instead of 0.5. The mark is looked at at once (`marked`) for the same reason.

**No answers sent one by one.** That would need no rollback. It needs a theorem that splits a page, and replies whose length isn't known at the beginning.

## Left open

Work on pages that are withheld and asked for again is bounded by the notices only. An allowance for new transitions is CA26H. Nothing here is proposed for a public interface.
