# Step CA18A: which derivation each delivered answer is (25 December)

Source: the brief CA18A in `doc/TASK-AGDA-CA18.md` and `doc/REVIEW-AGDA-THROUGH-621.md`. Base `e246aad5c507151036597e348246ab60e8d795b5`. Report `doc/reports/REPORT-CA18A.md`. New files only: `agda/clients/CA18A/`, `agda/test/refused/CA18A/`, `agda/ca18a/roots.txt`, `agda/caf3/inventory/CA18A.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The actual `reads`, tied to CA17A's labelled order, at each position of any served prefix | `Occurrences.certified`, from `named` and `occurrences` | Stated of `CA11J.RoundsCertified.reads` itself; `refuted` |
| R2. Branch words related to derivations of the same tree | `labelled-once`, by CA17A's `word-once`; `certified-word` | `tied`, `one-each` |
| R3. Values by projection | `certified-value` | It has no proof of its own |
| R4. What is needed to go on across two requests | `read-left`, `pages`, `named-on`, `as-one` | `one-session`, `two-readings`; `WrongTree`, `FromTheStart` refused |
| R5. No demand, ties below the limit, duplicates across pages, an empty round, a cut | `Controls.zero-demand`, `tied`, `one-each`, `empty-round`, `stopped` | By computing the certificate |
| R6. Exchanged certificates of equal values: old observations pass, the new one fails | `Controls.exchanged`, `refuted` | `Exchanged` refused |
| R7. The projection that hides a needed index | `Hidden`; report, section 4 | A copy with the name changed is refused there |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA18A/{Hidden,Labels,Session,Occurrences,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA18A/*` | Refused, outside both | The core's | None |

`Hidden` imports `Agda.Builtin.Reflection`, which CAF2's list admits. `Labels` rests on `Hidden`, CA14G's `Demand` and CA17A's `Words`. `Session` adds `CA11J.Rounds` and `RoundsCertified`. `Occurrences` adds CA17A's `Order` and `Served`, and CA10A and CA10J. No executable support, driver or library file.

## Decisions, and what was rejected

**Compare two runs, don't prove the order again (R1).** CA17A proves the order of the marked run. Following the reader through `Prefix.line` would repeat that proof with readers attached.

**A relation between states, not a function on trees.** The first idea was that the account commutes with changing the values of a tree. Stated as equations, each step needs a transport along `advance-change`. The relation needs none: every case holds by computation.

**An observer with any result, not words only.** The invariant never uses that the observations are words. So each stretch can start with the observer that the stretch before it left, and `pages` needs no invariant of its own (R4).

**The actual reader through a macro, not a private copy (R7).** A copy would need an extra theorem that it equals the original, and that theorem needs the same private name. The macro only finds names. What it returns is checked like any term.

**Equality of the value with its derivation, not of derivations at one value.** The second would need uniqueness of equality proofs on the values, which holds only for some types. The pair needs nothing, and gives the word and the value by projection.

**No new field in `Answers`.** The place belongs to this search's order. The engines have another one.

## Left open

The same for CA14G's other growth of the limit, for which CA17A has the order without marks. Which place an answer has in a session with another first limit. Placing the statement beside `RoundsCertified` is the owner's choice.
