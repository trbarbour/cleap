# Report: step CA36S (only the affected region is updated)

30 December 2026 · Claude for Timothy Barbour · Brief: CA36S in `doc/TASK-AGDA-CA36.md` (PR 1571) · Builds on [CA36D](REPORT-CA36D.md) and [CA36H](REPORT-CA36H.md) · Trace [`doc/trace/CA36S.md`](../trace/CA36S.md) · Base `a0f7454ef666a74a5a3af12fc1b16250b1a5271d` · Sources [`agda/clients/CA36S/`](../../agda/clients/CA36S), [`agda/test/refused/CA36S/`](../../agda/test/refused/CA36S), [`agda/ca36s/`](../../agda/ca36s)

## 1. Answer

**Yes. After each solve only the region with that question is read again, and the limits are exactly those of a fresh reading.** This is proved for any credit, any parts of it and any answer. A program compared both after each solve.

| Twelve regions, a look after each of 192 solves | Fresh readings (CA36D) | Parts kept | With CA36H's test too |
| --- | --- | --- | --- |
| Limits worked out for single regions | 2,292 | 202 | 202 |
| Cells looked up | 2,572,523 | 1,472,346 | 517,904 |
| Time, ms | 1,210 | 1,081 | **479** |

**The two steps belong together.** The parts take away nearly all that the regions cost. What is left is CA35S's own test of the whole ledger, and CA36H's carried test takes most of that away. With a late bridge the join is five times as fast as fresh readings.

**This pays off only for a caller who looks often.** With one look in the end nothing is saved, and about six times as much memory is in use, because the work on the parts waits until somebody looks.

A *region* is a set of blocks that hang together by pairs that aren't known to be empty (CA36D). Its limits are worked out again only when one of its own questions gets an answer.

## 2. How it works

| Event | What happens |
| --- | --- |
| Start | The blocks are cut into regions, one *part* for each. A part holds its members and the sum of the limits of its regions |
| A triple gets an answer | The part with all three members gets new limits. All others stay as they are |
| A pair gets an answer and shares something | The same, for the part with both members |
| **A pair turns out to be empty** | Its part is cut into its regions. Nobody else is looked at |
| A pair that was empty gets another answer | All parts are made again. No client asks this |
| Somebody looks | The parts are added up, and the sum is cut with the client's own limits, as in CA36D |

**One empty pair cuts a part into two at most.** It takes one connection away.

**A bridge needs no treatment of its own.** While a pair is open, its blocks stay together. So two regions are never joined later. They only come apart once nothing is left between them.

`Joining` also carries CA36H's test along. CA35S reads all pairs, triples and groups of four again to see whether its own limits can be closed. CA36H goes on from what was open.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **After any number of solves the limits from the parts are exactly those of a fresh reading by CA36D** | `agrees` |
| **The credit may come in any parts,** with the same limits and the same credit left | `in-parts` |
| The client's state is CA35S's | `watch-state` |
| **Each block is in exactly one part, exactly once, at any time.** So nothing is counted twice after a cut, and nothing is lost | `each-once` |
| The sum of the parts is the sum over the regions of all blocks | `parts-total` |
| An answer changes nothing that is read for a list without all its members: no region, no ledger of a region, no limit | `pair-elsewhere`, `store-elsewhere` |
| **After an answer the parts are right again,** whatever was asked and whatever the answer says | `answered-right` |
| **With CA36H's test the limits are the same too,** for any parts of the credit and any kind of look | `joined-agrees`, `blocks-agree` |
| They always hold the number of the union | `joined-around` |

The statements in the first seven rows need nothing from the ledger, not even that it is right. The last two are for CA27F's blocks, since CA36H's theorem needs a right ledger. `joined-agrees` takes that theorem as its premise and holds for any members.

## 4. Controls

All hold by `refl`.

| Case | Result | Name |
| --- | --- | --- |
| **Four blocks, one pair open** | One part, 12 to 24 | `four-before` |
| **The pair is empty** | Two parts, 8 to 16 and 8. Together 16 to 24, where the client has 12 to 24 | `four-cut`, `four-both` |
| **Five blocks on two sides. The tenth solve finds the last pair empty** | One part of 20 to 24, then two parts of 14 and 10 | `late-before`, `late-cut`, `late-both` |
| The ten solves in three parts | The same | `in-three` |
| **The oldest block is on both sides** | The sides stay together to the end: 4 and 20 | `bridge` |
| **A small ledger, where one part has a number that can't be right.** The other part is cut | The wrong number is still there, so that part wasn't read | `only-this-part` |
| Then a question about its own members | The number is put right | `the-other-part` |
| A pair that was empty now shares two | All in one part again | `joined-again`, `not-enough` |

**Refused:** two parts while the last pair is open (`OpenPair`), a new number for a part that the question isn't about (`OtherPart`), and only renewing the parts when an empty pair gets another answer (`RenewedOnly`). Each has a passing neighbour.

**Forty-six faults were planted in the code that computes,** one at a time in a copy. All were refused by proofs.

## 5. Compared after each solve

[`run.py`](../../agda/ca36s/run.py) gives 66,372 families of five blocks, which stand for all 2,869,685 on three bits, 8,197 others with up to six blocks, and 1,500 with two sides. After each single solve it compares three things: a fresh reading by CA36D, the kept parts, and the kept parts with CA36H's test. An account from the rows of the blocks works out the regions again from what was paid. **All agreed after each solve,** the limits of each region too.

| Families | Pairs by position first | Solves | An empty pair cuts a part | Other parts, which stayed as they were | Families with two parts or more in the end |
| --- | --- | --- | --- | --- | --- |
| **2,869,685 with five blocks on three bits** | No | 28,520,028 | 1,321,872 | 2,119,742 | 1,024,060 |
|  | Yes | 21,499,204 | 787,574 | 2,965,238 | 1,018,988 |
| 8,197 others | No | 39,064 | 756 | 9,838 | 3,907 |
|  | Yes | 35,938 | 624 | 8,908 | 3,905 |
| **1,500 with two sides** | No | 36,521 | 1,567 | 13,115 | 1,280 |
|  | Yes | 25,668 | 912 | 13,892 | 1,280 |

The first row of families counts what they stand for. All of it was also done with a client that looks at its own limits after each solve. Then each credit was given again in parts by chance. The limits and the parts were the same as with single solves. No solve cut a part into more than two.

## 6. Counted and measured

The client may use all solves and probes. *Own* reads only the client's own limits, without regions. *Afresh* is CA36D. Times are medians of seven rounds in ms.

| Request | A look after | Looks | Limits of single regions: afresh / kept | Cells: own | Afresh | Parts kept | With CA36H too | ms: own | Afresh | Parts kept | With CA36H too |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Twelve regions | Each solve | 192 | 2,292 / 202 | 1,391,081 | 2,572,523 | 1,472,346 | 517,904 | 956 | 1,210 | 1,081 | 479 |
| The same and a bridge, the newest block | Each solve | 193 | 2,123 / 203 | 1,200,034 | 2,506,313 | 1,324,028 | 307,434 | 647 | 1,004 | 724 | 233 |
| **The same and a late bridge,** the oldest block | Each solve | 193 | 2,123 / 203 | 1,106,787 | 2,403,326 | 1,232,188 | 271,114 | 625 | 980 | 646 | 200 |
| Twelve regions, pairs solved one by one | 100 solves | 19 | 37 / 25 | 7,145,579 | 7,428,692 | 7,528,903 | 1,145,207 | 2,888 | 2,989 | 3,265 | 871 |
| The same and a bridge, the newest block, pairs solved one by one | 100 solves | 20 | 53 / 33 | 7,445,097 | 7,819,329 | 7,940,444 | 1,014,799 | 2,837 | 3,373 | 3,193 | 740 |
| **The same and a late bridge,** the oldest block, pairs solved one by one | 100 solves | 20 | 55 / 32 | 7,406,993 | 7,782,637 | 7,880,526 | 954,795 | 2,905 | 3,107 | 3,342 | 679 |
| Twelve, and one that stays open | Each solve | 194 | 2,522 / 206 | 1,299,774 | 2,614,444 | 1,380,854 | 313,756 | 795 | 1,175 | 1,007 | 338 |
| One large region: 40 planes | 100 solves | 29 | 0 / 0 | 4,244,703 | 4,252,711 | 4,254,596 | 1,479,395 | 2,033 | 1,976 | 2,339 | 1,433 |

- **Kept parts add 6% to the cells of the client's own limits, where fresh readings add 85%** (twelve regions, a look after each solve). The limits of a region are worked out 202 times, and not 2,292 times.
- **A bridge changes little.** It joins two of the regions, so eleven are left. Whether it is the newest or the oldest block makes no difference to the parts.
- **Most of the rest is CA35S's own test,** and CA36H's takes that away. With both, a look after each solve takes 200 to 480 ms, and 980 to 1,210 ms afresh.
- **If all pairs are solved one by one, the parts alone save nothing.** Nearly all blocks are in one region until the end, and each empty pair makes the program look for a cut. The cells grow by 1 to 2%. With CA36H's test it is still 3.4 to 4.6 times as fast, since that test doesn't list triples before all pairs are known.
- **One large region costs nothing more.** Its limits aren't read, since one region tells nothing new.
- **If there is only one look, in the end, nothing is saved.** All ways take the same time within the noise.

**Memory.** With looks in between, live data is 0.9 to 5 MB, and the parts alone add 0.2 MB at most. With both kept it falls from 4.4 to 1.6 MB where pairs are solved one by one, and grows from 0.9 to 1.3 for the planes. **But if nobody looks for a long time, the work on the parts piles up:** 6.0 MB and not 0.9 for twelve regions, 5.1 and not 0.9 for the planes, with one look in the end.

**Method.** The pinned Agda with its own GHC flags. The counts are GHC's own, from a separate program. One warm-up, then seven rounds, interleaved. The whole process is timed, and starting and stopping takes about 1 ms. The machine was not quiet: the largest of seven is up to 1.8 times the median. So only differences by a factor mean anything here, and the counts show the rest. Live data comes from one more run with `+RTS -G1 -A64k -F0.1`, which collects all the time and so also near the end. No run was stopped or left out. All counts are in [`recorded.txt`](../../agda/ca36s/recorded.txt), all medians and ranges in [`times.txt`](../../agda/ca36s/times.txt), and the samples in [`raw.csv`](../../agda/ca36s/raw.csv).

## 7. Limits

- **The regions are those that the ledger can tell,** as in CA36D. That a part can't be divided further is checked by the account, not proved.
- **The client still asks for all regions together.** One region that can't be settled still ends CA35S's probes for the others.
- **The limits by region can get wider again when more is known,** as CA36D found. This step gives the same limits, so it does the same.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the ten modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca36s/run.py record'`, and `measure 7 agda/ca36s/raw.csv` | As in sections 5 and 6. By hand, not in CI. The parts were run one after the other with the same functions |
| `mypy --strict agda/ca36s/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca36s/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base a0f7454e…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **For a caller who looks at the limits while the solves go on, use `Joining`.** It has CA36D's narrower limits for less than the client's own limits cost before.
2. **For one look in the end, read afresh as CA36D does.**
3. **If looks can be rare, look now and then all the same,** so that the work doesn't pile up in memory.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
