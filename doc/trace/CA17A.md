# Step CA17A: the order of the hybrid search (25 December)

Source: the brief CA17A in `doc/TASK-AGDA-ROUNDS.md` and section 2 of `doc/REVIEW-AGDA-AFTER-564.md`, read after the work's first base `8aa4ec4`. Report `doc/reports/REPORT-CA17A.md`. New files under `agda/clients/CA17A/`, `agda/test/refused/CA17A/` and `agda/ca17a/`, and `agda/caf3/inventory/CA17A.tsv`, and one line of `doc/reports/REPORT-CA11J.md` that said there was no theorem yet. It imports landed modules only. Shared code, selectors, the workflow, the pin and existing scripts are unchanged.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The order of completed rounds from first limit b, with any earlier decisions | `Order.unit-order`, `whole-order` | The enumeration; `split-0`, `split-1`, `split-2` |
| R2. Ties by occurrence, not by value or bag | `Order.search-reads`, `band-reads`; `Sorting.sort-class`, `only-one` | `wrong-words` against `right-values`; `Exchanged` refused |
| R3. Tied to the bands that the machines emit | `Order.returned-values`, `returned-values′`; `Words.unmarked` | `split-*`, `right-words` |
| R4. A finite finishing bound, or every finite round | Both: `unit-order`, and `whole-order` with `need` | `LowLimit` refused |
| R5. The special cases | `cheapest-first`, `one-high-limit` | `split-0`, `split-2` |
| R6. Another first limit can reorder | `split`, `other-beginning` | `DepthFirst` refused |
| R7. Partial requests | `Prefix.unit-prefix`, `unit-complete`; `Words.marked-prefix` | `within-a-round`; every pause in the enumeration; `NotOver` refused |
| R8. The search that clients name | `Served.served-prefix`, `served-complete` | They are stated of `CA11J.Rounds.serve` itself |
| R9. An independent copy of the review's enumeration | `agda/ca17a/enumerate.py` | The review's five figures |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA17A/{Sorting,Order,Prefix,Words,Served,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA17A/*` | Refused, outside both | The core's | None |

`Order` rests on `Sorting`, on CA11E's price and on CA14G's `Bands` and `Rounds`. `Prefix` adds CA14G's `Machine`, `Counts` and `Demand`, and `Words` adds both. `Served` adds `CA11J.Rounds` and `RoundsCertified`. There is no compiled program, so no executable support, driver or library file.

## Decisions, and what was rejected

**The reference is the list of derivations, not of values (R2).** With values, an exchange of two equal answers would be the same list. With words as the only reference, each theorem of CA14G would need a second account of its derivations. So the order is proved of derivations, and words are derived from them in `Words`.

**Sorting is a function, with a theorem that nothing else fits.** A relation "is a stable ordering of" would need a proof that it has one solution. `sort` can also be computed, so the closed cases are `refl`. `only-one` shows that the choice of algorithm doesn't matter.

**One theorem for any increasing limits, and steps of one as a case (R1, R5).** The key is then the first limit that reaches the price. A direct proof for max(b, price) would say nothing of clients that double the limit.

**Partial requests by an invariant of the machine, not by cutting rounds (R7).** Relating each pause to a completed round would need the number of answers and transitions at each pause. The invariant needs neither.

**The machine on marked trees, not a second machine that carries positions (R3).** A second machine would need its own proof of agreement. Marking changes only the leaves, so the landed machine itself gives the evidence.

**`Served` repeats the link from a session to CA14G's requests.** `CA11J.RoundsCertified.as-requests` proves it, but over a private list of pairs, so `unit-prefix` can't be applied to it from outside. Making that name public would remove about 25 lines here. It is shared code, so it is left to its owner.

**Tests on Bool are defined by recursion** and not as indexed families, so that matching stays inside Cubical Agda's supported matches.

## Left open

How long the sorted beginning is after a given request (CA14G's `ask-is` bounds it). The order when limits are lowered or a session is restarted with another first limit, which `other-beginning` shows can't be a continuation.
