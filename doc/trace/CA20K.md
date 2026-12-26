# Step CA20K: replaying a checkpoint on the other store (26 December)

Source: the brief CA20K in `doc/TASK-AGDA-CA20.md`. Base `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`. Report `doc/reports/REPORT-CA20K.md`. New files only: `agda/clients/CA20K/`, `agda/test/refused/CA20K/`, `agda/ca20k/roots.txt`, `agda/caf3/inventory/CA20K.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. CA19J's three-field checkpoint of a list history, replayed into the compressed reader | `Readers.ported` with `Stores.faithful`; `ported-page` for what the replay hands over | `Controls.equal-values`, `gap-of-failures` |
| R2. Any later requests compared by answers and status | `Stores.across`, reply for reply | The same |
| R3. Certified origins compared | `Stores.origins-kept`, from CA19I's `same-origin-on-pages` | `one-origin-here` |
| R4. No equation between internal states | `Readers.Reader` has the state as an abstract type | `WrongStore` refused |
| R5. The reverse direction, or the exact missing hypothesis | `Readers.back`; the hypothesis `Faithful`, and `only-if` | `unfaithful` |
| R6. A page of equal values, a gap of failures, different first limits | `equal-values`, `gap-of-failures`, `first-limits` | By computing the session |
| R7. A defective reader that exchanges a branch label | `exchanged-labels`, `same-values`, `exchanged-wrong` | `ExchangedLabels` refused |
| R8. Whether a change in transition costs invalidates a checkpoint | `two-later`, `given-twice`, with CA17B's search; `same-count`, `one-checkpoint` for the two stores | `OtherCost` refused |
| R9. No new private-name reflection | The imports | No reflection import |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA20K/{Readers,Stores,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA20K/*` | Refused, outside both | The core's | None |

`Readers` rests on CA11J's `Rounds` and CA19J's `Runs` and `Marks`. `Stores` adds CA11J's two store modules, CA17D's `Machine` and `Same`, and CA19I's `Stores`. `Controls` adds CA17B's `Machine`. Through CA18A they depend on `CA18A.Hidden`, which reads two private names. This step adds no such reading.

## Decisions, and what was rejected

**A hypothesis on replies, not a relation between states (R4, R5).** The planning probe goes through CA11J's relation between the two stores' sessions. That proves the case, but doesn't say what another reader must satisfy. `Faithful` speaks only of what a client sees, and `only-if` shows that nothing weaker will do.

**Replies from the beginning are enough.** After a history the later replies are the rest of a longer list of requests. So no hypothesis about later states is needed.

**The compressed store counts by its own steps (R8).** Defining its count as the list's would make `one-checkpoint` empty.

**A landed search with another cost, not an invented one (R8).** CA17B's opens one waiting choice in a transition. It is a change that someone could really make.

**Origins by place, across two different first pages (R3).** The replay gives the first page by one request and the history by several. CA19I's theorem on two splits covers just that.

## Left open

A checkpoint with fewer fields is CA20J. A stored number that names the counting rule it belongs to.
