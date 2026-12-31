# Step CA36S: only the affected region is updated (30 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36S (PR 1571), and Tim's request of 30 December, 19:38 UTC. Base `a0f7454ef666a74a5a3af12fc1b16250b1a5271d`, which has CA36D and CA36H. Report `doc/reports/REPORT-CA36S.md`. New files only, under `agda/clients/CA36S/`, `agda/test/refused/CA36S/` and `agda/ca36s/`, with their lines in `agda/caf3/inventory/CA36S.tsv`. CA30R, CA34H, CA35S, CA36D, CA36H, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Update only the affected region on a probe | `Kept.renew`; `Writes.pair-elsewhere`, `store-elsewhere`: an answer changes nothing for a list without its members | `only-this-part`, `the-other-part`; refused `OtherPart`; `run.py` looks at all other parts after each solve |
| Handle a split caused by a newly empty pair | `Kept.split`, `cut-into`; `Mixed.cut-right` | `four-cut`, `late-cut`; refused `OpenPair`; `run.py` |
| Agreement with fresh regional checks | `Right.agrees`; with CA36H's test `JoinedRight.joined-agrees`, `blocks-agree` | `run.py` after each solve |
| No double counting across the split | `Once.each-once`, `Mixed.parts-total` | `run.py`: each block is in one part |
| Equivalence of divided grants | `Right.in-parts`; `joined-agrees` holds for any parts of the credit | `in-three`; `run.py`, the credit in parts by chance |
| The twelve-region case | `run.py`, `cases` | `recorded.txt`, `times.txt` |
| A late bridge | `run.py`, `oldest_bridge`, whose pairs are asked last | `bridge`; `recorded.txt`, `times.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA36S/{Kept,Mixed,Writes,Client,Right,Once,Joined,JoinedRight,Controls}` | Verified core | None |
| `clients/CA36S/Program` | Executable support | Char, String |
| `ca36s/Main.agda` | Outside both classes: input and output | IO |
| `test/refused/CA36S/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The parts lie beside CA35S's client and never change what it asks.** So its theorems stay as they are. Rejected: a client that asks by region. That is another order of asking, with other results.

**The ledger is asked again before a part is cut.** `can-part` tests that the pieces are apart, though they come from CA36D's regions, which are. So the proof needs no property of the way in which the pieces were found. It costs a second look at the pairs between the pieces.

**A pair that was apart and gets an answer all the same makes all parts new.** No client asks such a question. But the statement about one answer then holds for every answer, without a condition that a caller could overlook. Rejected: such a condition.

**The numbers of a part are those of CA36D, sum and count of its regions.** A part is always one region in all runs. That isn't needed for any theorem, since the sums are right in any case.

**CA36H's test is joined in a second client.** `Watching` keeps the parts alone, and `Joining` also the test. This shows what each of them saves.

**Compared through records.** The first form of `joined-agrees` was stated as an equation of limits and took 25 seconds, and its use for blocks 29 more. With the record `Agrees-at` the module takes 8 seconds in all.

## Left open

- That a part can't be divided further is checked by the account, not proved. It is the same gap as in CA36D.
- Probes for each region, as in CA36D.
