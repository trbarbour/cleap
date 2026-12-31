# Step CA36E: the triple sum corrected by the fours (30 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36E (PR 1571). Starting commit `001d878051e87f7514eb0b44309bd2989dde4260` (PR 1569). Report `doc/reports/REPORT-CA36E.md`. New files only, under `agda/clients/CA36E/`, `agda/test/refused/CA36E/` and `agda/ca36e/`, with their lines in `agda/caf3/inventory/CA36E.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The fourth-order identity on finite images | `Fifth.General.exact₅` | Agda, for any finite images; `thin₅-if-exact` is the converse |
| Each five certified by an empty subintersection | `Quads.all-fives`, `verdict` | `Right.each-five`, `never-in-five` |
| Zero for eliminated fours | `Quads.uncovered-in` lists only the others | `Right.left-out-is-none`, `candidates-total` |
| Exact counts of every other four | `Quads.lacking₄` | `Right.verdict-right`; `Controls.lacking-one`; `NoFour` is refused |
| Repeated occurrences | Members are positions, not images | `Controls.the-same-four`, `repeated` |
| Families of fewer than five | The same function | `Controls.few`, `ring`, `as-before` |
| Reject five identical singletons | `five-share` | `Controls.the-same-five`; `FivePoints` is refused |
| The histogram from masks, independently | `run.py`, `all_families` | `recorded.txt`, first table |
| Cross-tabulation with CA35S's open cases, representatives and weighted families apart | `run.py`, `report` | `recorded.txt`, second table |
| No performance claim from coverage alone | No timing is reported | Report, section 6 |
| A smallest negative control and a passing neighbour | Two refused files, each with `neighbour` | Agda |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA36E/{Fifth,Quads,Sums,Members,Right,Controls}` | Verified core | None |
| `clients/CA36E/Program` | Executable support | `Char`, `String` for requests |
| `ca36e/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA36E/*` | Refused | None |

## Decisions, and what was rejected

**The inequality is proved first, for all families.** Singles and triples together are never more than union, pairs and fours. The equation then needs one more fact, that no tuple is in five. So the lower limit costs no certificate.

**Answers for fours have a list of their own.** A ledger holds pairs and triples only. A larger ledger would have changed every landed client.

**Five are looked for only among answers.** The test needs all fours for its number anyway. A separate emptiness proof for five would be another kind of evidence with nothing gained.

**The smallest triple stands in for a missing four.** Zero in its place would make the lower limit too high, and wrong.

## Left open

CA36R puts this test into a client with a budget for fours. Families in which five blocks share a tuple stay without a number.
