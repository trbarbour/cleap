# Step CA30G: weights by any signed name of a class (27 December)

Source: `doc/TASK-AGDA-CA30.md`, CA30G (PR 1202). Report `doc/reports/REPORT-CA30G.md`. Starting commit `087b1f369ed54d39dcb70968ec6951830119a4de`. New files only, under `agda/clients/CA30G/`, `agda/test/refused/CA30G/` and `agda/ca30g/`, and `agda/caf3/inventory/CA30G.tsv`. It imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. CA29F's product weights don't change with the signed class representative | `Represent.signs-of`, `fibre-by`, `between` | `invariant`, `same-tuple`, `fibre-by-right`; engines `w`, `c`, `l` |
| R2. Both alternatives carried over explicitly | `Represent.turn`, `oriented` | `turned-right`, `turn-turn`; `one-alternative`; `OneAlternative` refused |
| R3. A hidden class | `Controls.hidden-class`, `seen-class` | `hidden-either`, `whole-either`; `HiddenLikeSeen` refused |
| R4. Repeated observed coordinates | `Controls.repeated` | 1,363 requests in `recorded.txt` |
| R5. Sign reversal | `Controls.reversal` | `named`; `NotTurned` refused |
| R6. Zero weight | `Controls.zero-weight` | 509 and 175 requests in `recorded.txt` |
| R7. A smallest counterexample to weights that aren't turned | `Controls.smallest` | `harmless`; engine `x` |
| R8. Independence explicit | `Represent.by-names`, a product over the classes | `still-apart` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA30G/{Represent,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA30G/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca30g/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA30G/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The meaning is given by the caller's names in a row, without the store (R1).** With a meaning by free names, invariance would hold by definition and say nothing about the caller.

**The store finds the signs, and the caller doesn't state them (R5).** A stated sign would be a second place for the same fact. A name of another class is found by the same walk and refused.

**The premise of `invariant` is that `signs-of` answers (R1).** `own-signs` shows that each store has such a choice, so the theorem isn't empty.

**The hidden classes are turned too (R3).** It isn't needed for the weight (`hidden-either`). Leaving it out would make the turn depend on the selection, for no gain that shows.

**No search for the class of a name given at the wrong place.** The order of the classes is part of the request, and a repair would hide a mistake.
