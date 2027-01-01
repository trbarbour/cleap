# Step CA37F: a cheap look for five blocks that share a tuple (31 December)

Source: `doc/TASK-AGDA-CA37.md`, CA37F (PR 1637). Starting commit `d9903a84b871aaf2d4d1d959928b16f54725d6b1`. Report `doc/reports/REPORT-CA37F.md`. New files only, under `agda/clients/CA37F/`, `agda/test/refused/CA37F/` and `agda/ca37f/`, with their lines in `agda/caf3/inventory/CA37F.tsv`. All shared files are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The anchor inequality, constructively, with the excess | `Right.General.anchor` | `anchor-right`, `search-right` |
| Known pairs and triples first, no new solves | `Anchor.at-least-of`, `at-most-of` read only | `Stops.turn-unless` looks before the fours; `as-a-turn` |
| Anchors of one, two and three | `Anchor.search` with sizes | `recorded.txt`; `longer-anchor`; `by-one`, `by-two`, `by-three` |
| Early stopping and full scanning | `Extent` | `recorded.txt`, found, tried and read |
| An unknown entry can't justify a positive result | 0 for what isn't known, `nothing` for an anchor | `nothing-unknown`; `FromUnknown` is refused; small budgets in `recorded.txt` |
| Equality | | `missed`, `rightly-none`; `EqualityIsEnough` is refused |
| Repeated images at distinct places | | `five-times-the-same` |
| A true overlap that is missed | | `missed` |
| The review's counts | `run.py`, `Rows.excess` | 249, 1,395 and 1,538 in `recorded.txt` |
| Reads and avoided fours on unresolved inputs | `run.py`, `anchors` | `recorded.txt` |
| What stopping forfeits | `run.py`, `stopping` | `recorded.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA37F/{Anchor,Right,Controls}` | Verified core | None |
| `clients/CA37F/Program` | Executable support | `Char`, `String` for requests |
| `ca37f/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA37F/*` | Refused | None |

## Decisions, and what was rejected

**The largest others, not each choice of them.** For one anchor the best m decide. Trying each choice would multiply the reads.

**The five are tested for being different.** The search gives different members anyway. The test costs ten comparisons for a five that is found, and makes the theorem independent of how the anchors are listed.

**A proof by two sets inside P, not by counting rows.** It needs no list of tuples and uses a theorem that is landed.

**The look decides only a budget.** So CA36R's theorems hold without a new proof.

**The excess isn't added to the lower limit.** That it may be is CA37E's theorem, which isn't in this step's base.

## Left open

Whether a count should look is CA37R's question, and an offer beside the installed client is Tim's.
