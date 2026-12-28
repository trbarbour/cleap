# Step CA32C: an index of decided keys in the hunt (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32C (PR 1315). Starting commit `be9e3a710e05983cd126d2d6187236abf04083e6`, which has CA31C (PR 1282) and CA31Q (PR 1306). Report `doc/reports/REPORT-CA32C.md`. New files only, under `agda/clients/CA32C/`, `agda/test/refused/CA32C/` and `agda/ca32c/`, with their lines in `agda/caf3/inventory/CA32C.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A persistent index replaces the list of decided keys | `Indexed`, with CA19G's index | `run.py`: the old step isn't entered |
| Guide order and the line of alternatives are kept | `Same.probe-same`, `hunt-same`, `first-found` | Agda; `Controls.line-after`; `run.py` |
| All three outcomes at every probe budget | `Look.same-outcome` | Agda; `Controls.outcomes`; `run.py` |
| The small deciding search is off at first | `Indexed` doesn't have it; the old hunt with 0 there | Agda |
| Repeated keys, siblings that differ, prior decisions | `Controls.comes-twice`, `kept-apart`, `before` | Agda; refused `OneIndexForAll`; `run.py` |
| Passed choices and compared bits | `Cost.same-passes`, `spent-low`, `hunt-spent`, `list-low` | Agda; `recorded.txt` |
| Allocation and time with construction, on CA31Q's long losing probe and on short cases | `run.py measure` | `measured.txt`, `raw.csv` |
| A smallest negative control and a passing neighbour | Two refused files, each with `neighbour` | Agda |
| An independent model, seven interleaved rounds | The account in `run.py` | `run.py`, `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA32C/{Indexed,Same,Look,Cost,Controls}` | Verified core | None |
| `clients/CA32C/Program` | Executable support | `Char`, `String` for requests |
| `ca32c/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA32C/*` | Refused | None |

## Decisions, and what was rejected

**The hunt that runs carries no proofs.** It is a function on trees, and `Same` relates it to CA31C's. Carrying an index inside CA31C's proofs would have repeated all of them.

**The relation between index and list is agreement for every key,** not that the index is made from the list. So nothing depends on the order of insertion.

**The path is compared with the old probe's,** since the functions that carry a path outwards are private in CA31C.

**CA19G's index is used as it is,** though it can hold several values for a key. Its first value is the newest decision.

## Left open

The joined client with a limit on comparisons (CA32Q). Live memory of many open parts.
