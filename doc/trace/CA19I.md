# Step CA19I: which derivation each answer is, with compressed stores (25 December)

Source: the brief CA19I in `doc/TASK-AGDA-CA19.md`. Base `c353322ba229bb862f5ac0eda121e833d5f614bd`. Report `doc/reports/REPORT-CA19I.md`. New files only: `agda/clients/CA19I/`, `agda/test/refused/CA19I/`, `agda/ca19i/roots.txt`, `agda/caf3/inventory/CA19I.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. How membership, its ordinal and the source reader move under substitution, by equality induction | `Stores.moved` | Used for `certified-in` |
| R2. Both stores, arbitrary requests, from the public start, about the actual reader | `Stores.certified-in`, of `CA11J.RoundsStoresCertified.answers-by-rounds-in` | `apart`; `refuted` |
| R3. The same origin at equal ordinals across two page splits | `Stores.same-origin-on-pages`, from `certified₂`; `same-origin` without pages | `two-splits`, `later-word`; `PageFromZero` refused |
| R4. No new sorting argument, no axiom about equality proofs, no private name | `certified-in` uses CA18A's `certified-source` as it stands | The imports; `--cubical-compatible`; no reflection |
| R5. Equal values on different branches | `Controls.five`, `apart` | Words written by hand |
| R6. Empty replies and an early cut | `empty-replies`, `stopped`, `undisturbed` | By computing the session |
| R7. Another first limit | `other-limit` | `OtherLimit` refused |
| R8. Equal-valued origins exchanged | `swapped`, `reads-the-other`, `refuted` | `Exchanged` refused |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA19I/{Stores,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA19I/*` | Refused, outside both | The core's | None |

`Stores` rests on CA18A's `Occurrences` and CA11J's `RoundsStores` and `RoundsStoresCertified`. Through CA18A it also depends on `CA18A.Hidden`, whose macro reads two private names. This step adds no such reading.

## Decisions, and what was rejected

**Move the statement, don't prove it for the second store (R1, R4).** The compressed store's certificate is by definition a transport of the other one. A relation between the two runs would prove again what `same-given` says.

**One lemma for the three things together (R1).** Separate lemmas for the position, its place and the reader need an extra equation that they speak about the same position.

**No equation between certificates.** The positions of the two outcomes have different types, so it would need the transport in its statement. A client needs only the origin at a place.

**A list of origins that names no store (R2, R3).** `origins p first` depends on the program and the first limit alone. So one lookup compares stores, requests and pages.

**The second page as part of the whole session (R3).** Its reader is that of all requests together, at a position moved past the first page. A certificate for the page alone would need a new interface.

**Exchange positions behind an opaque name (R8).** Comparing two unfolded certificates by computation didn't finish in two minutes. With only the positions unfolded the file is checked in seconds.

## Left open

How a client stores the first limit and the count is CA19J. Other growth of the limit, and trees that aren't finite, are as CA18A left them.
