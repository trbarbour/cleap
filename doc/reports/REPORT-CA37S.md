# Report: step CA37S (a queue for each region, and limits that never get wider)

1 January 2027 · Claude for Timothy Barbour · Brief: CA37S in `doc/TASK-AGDA-CA37.md` (PR 1637) · Builds on [CA37D](REPORT-CA37D.md), [CA37H](REPORT-CA37H.md) and [CA37L](REPORT-CA37L.md) · Trace [`doc/trace/CA37S.md`](../trace/CA37S.md) · Base `4a43aff6a16dac057b5784f3416a0d97ffea5d02` · Sources [`agda/clients/CA37S/`](../../agda/clients/CA37S), [`agda/test/refused/CA37S/`](../../agda/test/refused/CA37S), [`agda/ca37s/`](../../agda/ca37s)

## 1. Answer

**Each region can keep a queue, also while other regions split, and the client still does exactly what CA37D's does.** A queue holds the region's members, its limits and its next question. An answer changes only the queue of the region that has all members of the question. It is proved that after any solves the queues say what a fresh reading of the whole ledger says.

| If somebody looks | Time, against fresh readings |
| --- | --- |
| After each solve | **22 to 26% less** |
| Only in the end, and the regions ask all questions | 12% less |
| Only in the end, after the client's own rounds | 2 to 3% less |

**What is published never gets wider.** Each look is cut with all looks before it. This matters: **a later reading can say less than an earlier one.** In one family of five blocks the reading after two solves is 8 to 10, and after three solves 7 to 8. A caller who has looked both times knows that the number is 8. One who looks only after the third solve doesn't.

**Seldom looking costs little knowledge.** Among 1,500 families on two sides with a cut credit, one look in the end says less than a look after each solve in 11. Among the families of five blocks it is 1 in 2,000.

**Waiting work costs memory only without probes.** In one large region, queues that nobody asks for hold 5.7 MB. Brought up to date after each 16 solves they hold 0.9 MB, as much as CA37D's client.

## 2. How it works

| Step | What happens |
| --- | --- |
| 1 | The client is CA37D's: one ledger, one credit, one budget. Beside it there is a list of queues, one for each region. They are worked out when somebody needs them, and then only once |
| 2 | After a solve, the queue of the region with all members of the question is made anew. Each other queue is kept as it is |
| 3 | If a pair turns out to be empty, the regions are read again. A region with the same members keeps its queue, and the parts of a split get new ones |
| 4 | For a probe, the queues are ranked as in CA37D, and the first one with an open question asks it |
| 5 | A look adds up the limits of the queues, cuts the sum with the client's limits, and cuts this with everything that was published before |
| 6 | CA37H's pace says after how many solves the list of queues is brought up to date if nobody looks. Only who is in which queue is settled then, not the limits |

## 3. What is proved

For any credit, budget, parts of the credit, looks and pace. Only the last two rows need the rotation; the others hold for any order of the regions.

| Statement | Name |
| --- | --- |
| **The client's state is CA37D's after each part.** So nothing is paid twice, and all else that is proved there holds here | `same-state` |
| **The queues are those that a fresh reading of this ledger gives** | `always-well`, `renewed-right` |
| The queues choose the question that CA37D's certificate chooses, and the same region pays | `chosen-right` |
| A region without the whole question keeps its limits and its next question | `elsewhere` |
| The limits of the queues are CA36D's limits by region | `well-limits` |
| **What is published is the cut of all fresh readings until then** | `same-published` |
| **It never gets wider,** and isn't wider than the newest reading | `never-wider`, `within-now` |
| **It holds the number of the union** | `published-around` |
| Regions never join: each one lies in one of the earlier ones | `in-one-before` |
| **A region that waits isn't passed over for ever** | `soon-served`, `its-turn-comes` |

**The last statement in full.** A region *waits* while it stays a region, isn't done and isn't asked. Say *p* was paid for it. Then there are at most *r* · (*p* + 1) probes while it waits, where *r* is the number of regions in the end. So if credit and budget pay for more probes than that, it is asked before, or it is done or cut. CA37D has this for a single probe. Here other regions may split in between.

## 4. Controls

All hold by `refl`.

| Case | Result | Name |
| --- | --- | --- |
| **Four blocks on two sides.** After four solves | One queue, 20 to 28, has paid 4 | `before-the-split` |
| After the fifth | Two queues: 12 with 1 paid, and 8 to 16 with 4 paid | `at-the-split` |
| After nine | 24, with 6 probes | `in-the-end` |
| With more looks, and at a pace | The same | `with-more-looks`, `at-a-pace` |
| When the queues are brought up to date | After each second solve, or after 1, 3, 7 | `its-pace` |
| **Which queues are kept.** They have marks that no ledger says | Only the one that was asked loses its mark | `only-the-one-asked` |
| A question with members of two regions | Both are kept | `both-kept` |
| The queue of a region before its split | Nothing of it is taken | `none-of-the-whole` |
| **Five blocks with eight tuples.** One look after two solves | 8 to 10 | `after-two` |
| One look after three solves | 7 to 8 | `only-after-three` |
| Both looks | 8 | `after-both` |

Agda refuses three wrong versions, each next to a right one:

| File | What is wrong |
| --- | --- |
| `LooksOnce` | One look after three solves tells what two looks tell |
| `KeptTooLong` | The queue of the region that was asked is kept |
| `StillOne` | After the split there is still one queue |

**38 planted faults in the code** (`Queues`, `Client`) are all refused, 20 of them by a control and 18 by a proof. The controls were asked first. One fault, in the pace, was found only after `its-pace` had been added: the pace changes no result, so no theorem sees it.

## 5. Compared with fresh readings and with an account from the rows

`ca37s/run.py` has each request answered by CA37D's client and by the queues, at four paces in turn. **All lines are the same.** CA37D's account judges them: it works the regions out again from the rows before each probe, and looks at whose turn it is, at what was paid for whom and at every number. What is published must be the cut of all readings until then.

The families: each tenth class of five blocks on three bits (6,638, which stand for 286,607), 8,197 others with up to 6 blocks, and 1,500 on two sides. Each with enough credit and with credit and budget cut at random, in four orders, and with looks after each solve, after each fourth one and only in the end. In the table the regions are asked in rotation. With the smallest first the numbers are nearly the same.

| Families | Credit | The client asks | Together | With several regions | Split between two probes | Some reading got wider | Less is known with a look after each fourth solve | With one in the end |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Five blocks on three bits | Enough | Its own rounds first | 286,607 | 101,062 | 0 | 6,180 | 0 | 0 |
| Five blocks on three bits | Enough | Regions alone | 286,607 | 101,136 | 69,016 | 0 | 0 | 0 |
| Five blocks on three bits | Cut | Its own rounds first | 286,607 | 85,284 | 0 | 4,908 | 144 | 144 |
| Five blocks on three bits | Cut | Regions alone | 286,607 | 72,018 | 34,618 | 0 | 0 | 0 |
| Others | Enough | Its own rounds first | 8,197 | 3,812 | 0 | 137 | 0 | 0 |
| Others | Enough | Regions alone | 8,197 | 3,804 | 337 | 0 | 0 | 0 |
| Others | Cut | Its own rounds first | 8,197 | 3,722 | 0 | 119 | 11 | 11 |
| Others | Cut | Regions alone | 8,197 | 3,647 | 131 | 0 | 0 | 0 |
| Two sides | Enough | Its own rounds first | 1,500 | 1,257 | 0 | 237 | 1 | 1 |
| Two sides | Enough | Regions alone | 1,500 | 1,239 | 621 | 2 | 0 | 0 |
| Two sides | Cut | Its own rounds first | 1,500 | 1,133 | 0 | 218 | 9 | 11 |
| Two sides | Cut | Regions alone | 1,500 | 837 | 97 | 2 | 0 | 0 |

- **Some readings get wider, in up to 16% of the families on two sides.** Limits come from a plan that is chosen again for each ledger, and with more known a worse one can be chosen. In section 4's example the two regions are the same at both looks.
- **The regions alone show this in few families.** Once the client's own rounds are over, it cuts its own limits again after each probe and keeps the best. During the rounds it does so only between them.
- **With enough credit almost nothing is lost by looking late.** The number is known in the end anyway.

Eight malformed requests are refused.

**On the larger families,** with a mark after each 16 solves:

| Twelve regions | Looks, one after each solve | Of these, readings that say less than was published | Marks at which a first look says less | By at most |
| --- | --- | --- | --- | --- |
| One probe each | 209 | 0 | 0 of 13 | 0 |
| One probe each, and one blocked | 209 | 8 | 1 of 13 | 2 |
| One to three probes each | 241 | 0 | 0 of 15 | 0 |
| One to three, and one blocked | 241 | 17 | 1 of 15 | 2 |
| One to three, and a bridge | 241 | 8 | 0 of 15 | 0 |
| One to three, and a late bridge | 241 | 0 | 0 of 15 | 0 |

The regions of these families ask after the client's own rounds here.

## 6. Counted

A *cell* is a number that is looked up in a ledger. *Renamed* are thirds that are copied into the ledger of a region. Credit and budget are enough for all.

| The client asks | Looks | Twelve regions | Probes | Queues made | Questions looked for | Cells: anew | Queues | Renamed: anew | Queues |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Its own rounds first | Once, in the end | One probe each | 12 | 204 | 24 | 492,575 | 448,439 | 216 | 216 |
|  |  | One to three, and one blocked | 26 | 251 | 39 | 1,204,496 | 1,088,912 | 1,180 | 468 |
|  |  | One to three, and a late bridge | 23 | 237 | 35 | 987,337 | 896,776 | 1,128 | 434 |
|  | After each solve | One probe each | 12 | 204 | 24 | 2,642,525 | 1,489,626 | 4,032 | 396 |
|  |  | One to three, and one blocked | 26 | 251 | 39 | 4,692,959 | 2,754,372 | 7,591 | 651 |
|  |  | One to three, and a late bridge | 23 | 246 | 35 | 4,207,129 | 2,400,453 | 6,879 | 627 |
| Regions alone | Once, in the end | One probe each | 192 | 204 | 204 | 3,469,312 | 2,809,336 | 2,016 | 2,016 |
|  |  | One to three, and one blocked | 237 | 250 | 250 | 5,791,328 | 4,616,582 | 12,186 | 2,460 |
|  |  | One to three, and a late bridge | 230 | 242 | 242 | 5,030,788 | 4,047,783 | 11,586 | 2,316 |
|  | After each solve | One probe each | 192 | 204 | 204 | 5,562,358 | 3,806,869 | 22,932 | 2,016 |
|  |  | One to three, and one blocked | 237 | 250 | 250 | 9,097,885 | 6,123,111 | 41,610 | 2,460 |
|  |  | One to three, and a late bridge | 230 | 242 | 242 | 8,256,393 | 5,566,260 | 41,166 | 2,316 |

- **One queue is made for each solve, and the regions at the start.** CA37D's client reads regions again for each probe and each look.
- **Most cells of a look belong to CA35S's test of the whole ledger,** for the client's own limits. Looks add no queues, and the sum of limits that are there needs no cell. CA36H can carry that test along, which isn't joined here (section 8).
- The forced work is really done: the list of queues was brought up to date 192 times for 192 solves, and 12 times with an interval of 16. In the one large region it was 2,899 and 181 times.

## 7. Measured

Elapsed milliseconds: median of seven interleaved rounds after a warm-up, and the range. The whole process is timed, with reading and printing. Starting and stopping takes 0.6 ms. None was stopped. *Queues* never work ahead here. Raw samples: [`raw.csv`](../../agda/ca37s/raw.csv), all rows: [`times.txt`](../../agda/ca37s/times.txt).

| The client asks | Looks | Twelve regions | Read anew | Queues | | MB allocated: anew | Queues |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Its own rounds first | Once, in the end | One probe each | 273 (264 to 277) | 265 (256 to 387) | −3% | 584 | 581 |
|  |  | One to three, and one blocked | 767 (748 to 823) | 750 (731 to 928) | −2% | 1,721 | 1,716 |
|  |  | One to three, and a late bridge | 596 (572 to 631) | 580 (566 to 596) | −3% | 1,310 | 1,306 |
|  | After each 16 solves | One probe each | 299 (290 to 304) | 288 (276 to 292) | −4% | 600 | 590 |
|  |  | One to three, and one blocked | 824 (792 to 873) | 782 (756 to 797) | −5% | 1,782 | 1,763 |
|  |  | One to three, and a late bridge | 642 (610 to 666) | 617 (573 to 625) | −4% | 1,394 | 1,380 |
|  | After each solve | One probe each | 735 (729 to 741) | 546 (536 to 552) | −26% | 941 | 777 |
|  |  | One to three, and one blocked | 1,600 (1,564 to 1,638) | 1,244 (1,205 to 1,262) | −22% | 2,239 | 1,985 |
|  |  | One to three, and a late bridge | 1,338 (1,278 to 1,351) | 1,018 (975 to 1,046) | −24% | 1,814 | 1,579 |
| Regions alone | Once, in the end | One probe each | 1,293 (1,269 to 1,394) | 1,131 (1,117 to 1,191) | −12% | 1,752 | 1,700 |
|  |  | One to three, and one blocked | 2,452 (2,375 to 2,470) | 2,151 (2,047 to 2,162) | −12% | 3,360 | 3,262 |
|  |  | One to three, and a late bridge | 1,956 (1,929 to 2,149) | 1,714 (1,682 to 1,746) | −12% | 2,565 | 2,484 |
|  | After each 16 solves | One probe each | 1,323 (1,289 to 2,038) | 1,143 (1,126 to 1,166) | −14% | 1,772 | 1,711 |
|  |  | One to three, and one blocked | 2,532 (2,411 to 2,556) | 2,174 (2,061 to 2,193) | −14% | 3,442 | 3,332 |
|  |  | One to three, and a late bridge | 2,045 (1,987 to 2,538) | 1,759 (1,727 to 1,835) | −14% | 2,679 | 2,589 |
|  | After each solve | One probe each | 1,809 (1,769 to 2,231) | 1,390 (1,348 to 1,423) | −23% | 2,340 | 2,071 |
|  |  | One to three, and one blocked | 3,389 (3,208 to 3,467) | 2,592 (2,481 to 2,613) | −24% | 4,161 | 3,720 |
|  |  | One to three, and a late bridge | 2,863 (2,750 to 3,100) | 2,154 (2,075 to 2,473) | −25% | 3,358 | 2,964 |

**Delayed work.** Live data is the largest seen in one more run with frequent full collections (`-G1 -A64k -F0.1`). With twelve regions it is the same for all, 2.0 to 2.9 MB: each probe asks the queues, so nothing waits for long. **One large region has no probes.** Forty planes with 2,899 solves, and one look in the end:

| | ms | MB allocated | Live MB | The queues were settled |
| --- | --- | --- | --- | --- |
| CA37D's client | 698 (677 to 699) | 869 | 0.87 | 0 times |
| Queues, never ahead | 718 (694 to 723) | 872 | 5.68 | 0 times |
| **Queues, after each 16 solves** | 711 (688 to 715) | 873 | 0.88 | 181 times |
| Queues, after each solve | 714 (697 to 722) | 928 | 0.96 | 2,899 times |

## 8. Limits

- **A look still tests the whole ledger for the client's own limits.** With a look after each solve, that is most of what is left. CA36H carries this test along, and CA36S joins it with limits by region. The same could be done here.
- **After an answer a region is read again as a whole,** not only the part that changed.
- **The bound for a waiting region counts probes, not time.** It says nothing for the order by size, in which a large region can wait until all smaller ones are done.
- **The interval of 16 is CA37H's.** Here it was compared with 1 and with never, on families of 40 to 60 blocks.
- **The proof doesn't say that forced work is done.** Only the counts show it.
- The compiled behaviour was compared and measured, not proved.

## 9. Checks

| Check | Result |
| --- | --- |
| All modules of `clients/CA37S` and the three refused files | Accepted, and refused with their messages |
| `agda/caf2/run.sh roots` with the seven core modules | Passed. Only `Agda.Primitive` is trusted |
| `agda/caf3/gate.py inventory --base 4a43aff6a16dac057b5784f3416a0d97ffea5d02` and `scripts/check-trace.sh` | Passed |
| `mypy --strict` on `run.py` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 to 7 only:** the reader of requests, `primForce`, Agda's compiler, GHC and the Python account. No postulate, hole, primitive or builtin binding, and no unresolved assumption. The core takes `force` as a parameter with the law `force x f = f x`, so `Agda.Builtin.Strict` is only in `Program`.

## 10. Recommendation

1. **Use the queues for a caller who looks while the solves go on,** or if the regions ask the questions.
2. **Publish the cut of all looks.** It costs nothing, and a later reading can be worse.
3. **Bring the queues up to date after each 16 solves.** It takes no more time here and keeps the memory small.
4. **For one look in the end after the client's own rounds, CA37D's client is as good.**
5. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
