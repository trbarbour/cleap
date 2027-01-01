# Report: step CA38K (what should run first)

1 January 2027 · Claude for Timothy Barbour · Brief: CA38K in `doc/TASK-AGDA-CA38.md` (PR 1701) · Builds on [CA37G](REPORT-CA37G.md), [CA37R](REPORT-CA37R.md), [CA36D](REPORT-CA36D.md) and [CA35S](REPORT-CA35S.md) · Trace [`doc/trace/CA38K.md`](../trace/CA38K.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38K/`](../../agda/clients/CA38K), [`agda/test/refused/CA38K/`](../../agda/test/refused/CA38K), [`agda/ca38k/`](../../agda/ca38k)

## 1. Answer

**For the number itself, count directly at once (CA37G), with nothing before it.** It was the fastest way that always gives the number in five of seven fresh classes, and on the held-out families of before.

| 300 families, all numbers wanted, ms | Direct at once | Client first, then by region | CA37R | By region from the start |
| --- | --- | --- | --- | --- |
| Held-out, from before | **138** | 392 | 519 | 249 |
| Fresh, as before and unfiltered | **93** | 242 | 310 | 177 |
| Low overlap | **340** | 834 | 814 | 590 |
| Containment | 111 | 117 | **90** | 220 |
| Repeated images | **85** | 313 | 303 | 273 |
| Large hidden chains | **374** | 2,868 | 3,348 | 555 |
| Separate regions in sight | 1,779 | 5,083 | 5,539 | **1,578** |
| Separate regions behind hidden names | **1,906** | 8,409 | 8,887 | stopped at 10,000 |

**For limits with a credit that isn't enough, run the ordinary client first and let direct counting have the rest.** At a credit of 40 the mean width for the 3,000 is 1.58, against 12.31 for direct counting. The exception is repeated images, where direct counting is narrower from 40 on.

**The named option isn't justified.** It counts by region only if the hints separate the blocks. The rule was fixed before the fresh sample was run: at most 0.9 of the time of direct counting for regions in sight, and at most 1.1 in every other class. It takes 1.39 there, and between 1.36 and 1.78 in five others. In the last class it was stopped.

**Ordinary alone shouldn't be used for the number.** It leaves 1,382 of the 3,000 without it, whatever the credit.

## 2. The policies

`First.Run.run` has one credit for everything. A solve of two blocks or more costs one of it, whoever asks: the client, the sum with fours or direct counting. Each part gets what the part before has left. So policies can be compared at the same credit.

| Policy | What it does |
| --- | --- |
| `straight` | CA37G's direct count of all blocks |
| `after k` | CA35S's client with at most k, and then direct counting region by region. Measured for 0, 5, 10, 20, 40, and all that the client asks for |
| `ordinary` | CA35S's client alone, with CA36D's limits by region |
| `joined` | CA37R's client |
| `chosen`, the option | `after 0` if the hints give two regions or more, otherwise `straight` |

The hints are pairs that share nothing by their positions. They need no solve of two blocks.

## 3. What is proved

For all blocks, any hints and any credit.

| Statement | Name |
| --- | --- |
| The number is between the limits of every policy | `Right.safe` |
| **No policy spends more than the credit** | `Spent.within` |
| Enough credit gives the number, for each policy that ends with direct counting | `Right.ends` |
| For the option 2ⁿ − n − 1 is enough for n blocks | `Right.chosen-ends` |
| **Counting by region never needs more solves than counting all blocks together**, for any ledger | `Bound.no-dearer` |

`Right.Enough` is empty for `ordinary` and `joined`. So nothing is claimed about them with enough credit, although CA37R gave every number here.

`no-dearer` is about the bound on solves. Time is only measured, and section 7 shows that fewer solves can take longer.

## 4. Controls

All hold by `refl`, in a module that no other one imports.

| Case | Credit | Limits | Name |
| --- | --- | --- | --- |
| Four blocks in a ring, direct at once | 11 | 7 to 7 | `at-once` |
| … one less | 10 | 5 to 9 | `at-once` |
| The client pays three pairs first, and direct counting pays them again | 11 | 6 to 10 | `paid-twice` |
| Ordinary alone, any credit | 100 | 7 to 8 | `with-the-sum` |
| Two regions of three blocks in sight, the option | 8 | 14 to 14 | `each-side` |
| … direct at once | 8 | 5 to 19 | `each-side` |
| The same behind a hidden name: the hints see nothing | 8 | 5 to 19 | `not-seen` |

**Refused,** each with a passing neighbour: the number with one solve too few (`TooEarly`), a pair that is paid once although it is solved twice (`PaidOnce`), and the option by region for sides behind a hidden name (`UnseenSides`). Sixteen planted faults were each refused by a proof.

## 5. Equal credit: the families of before

[`run.py`](../../agda/ca38k/run.py) checks each reply against the rows of the blocks. All direct counting is followed by CA37G's model: the limits, the solves and the empty ones. Each cell has the numbers known and the mean width of the limits.

| The 3,000, credit | Direct at once | 20, then by region | Client first, then by region | Ordinary alone | CA37R |
| --- | --- | --- | --- | --- | --- |
| 10 | 94 · 29.91 | 212 · 11.70 | 212 · 11.70 | 197 · 13.47 | 180 · 14.33 |
| 20 | 678 · 23.25 | 934 · **6.46** | 934 · **6.46** | 906 · 9.06 | **1,033** · 9.84 |
| 40 | 1,806 · 12.31 | 1,091 · 6.35 | 1,716 · 1.58 | 1,578 · 1.78 | **2,075** · **1.46** |
| 80 | **2,756** · 2.80 | 2,470 · 3.11 | 2,302 · 0.86 | 1,618 · 1.34 | 2,364 · **0.78** |
| Enough | 3,000 | 3,000 | 3,000 | 1,618 · 1.34 | 3,000 |
| Solves with enough credit | **121,711** | 156,302 | 156,267 | 84,259 | 143,842 |
| … of these, paid by the client before | 0 | 37,099 | 45,236 | | not counted |

| The 1,114 that need more than pairs and triples | Direct at once | 20, then by region | Client first, then by region | Ordinary alone | CA37R |
| --- | --- | --- | --- | --- | --- |
| Credit 40 | **356** · 25.36 | 69 · 12.94 | 67 · 3.89 | 0 · 4.30 | 239 · **3.80** |
| Credit 80 | **907** · 6.44 | 686 · 7.51 | 452 · 2.26 | 0 · 3.24 | 478 · **2.11** |
| Solves with enough credit | **63,595** | 85,518 | 107,774 | 44,233, none known | 103,562 |

- **A short prefix is the worst of both.** What the client pays is solved again, because its ledger keeps numbers and not the joint blocks.
- By region from the start needs 121,649 solves, 62 fewer than direct at once. These families hardly fall apart.

The prefixes 5, 10 and 40 and the 1,114 at all credits are in [`known.txt`](../../agda/ca38k/known.txt).

## 6. Equal credit: the fresh sample

Seven classes of 300 families, with nothing filtered out. The policies, the seeds and the rule were committed and pushed in `566750f0`, before the sample was first run.

| Numbers known of 300 at credit 80 · mean width | Blocks | Direct at once | The option | Client first, then by region | CA37R |
| --- | --- | --- | --- | --- | --- |
| As before, unfiltered | 5–9 | **277** · 2.89 | **277** · 2.89 | 264 · 0.50 | 268 · 0.46 |
| Low overlap | 6–16 | 214 · 29.15 | 214 · 29.14 | 200 · 4.69 | **255** · 5.69 |
| Containment | 5–11 | 292 · 1.01 | 292 · 1.01 | **300** · 0 | **300** · 0 |
| Repeated images | 5–11 | **300** · 0 | **300** · 0 | 297 · 0.01 | 296 · 0.02 |
| Large hidden chains | 5–9 | **269** · 5.95 | **269** · 5.95 | 211 · 1.73 | 225 · 1.46 |
| Separate regions in sight | 5–65 | 47 · 81.37 | 244 · 3.38 | 258 · 0.61 | **268** · 2.38 |
| Separate regions behind hidden names | 5–64 | 33 · 78.30 | 33 · 78.30 | **34** · 73.06 | **34** · 82.04 |

| Solves with enough credit | Direct at once | The option | Client first, then by region | CA37R |
| --- | --- | --- | --- | --- |
| Low overlap | 18,939 | 18,931 | 24,605 | **17,375** |
| Containment | 7,566 | 7,522 | **5,636** | **5,636** |
| Separate regions in sight | 162,578 | 15,651 | 14,394 | **13,677** |
| Separate regions behind hidden names | **154,662** | **154,662** | 165,506 | 164,860 |

**Each of the three pinned expectations failed in part.**

| Expected | Found |
| --- | --- |
| Direct at once gives the most numbers at a credit of 80 or more | At 80 in three of seven classes. CA37R or the client gives more in the other four |
| Direct at once takes the least time in each class but the regions in sight | Yes, except containment, where the client alone already finds every number |
| The client first gives a smaller mean width at each credit below enough | Yes, except repeated images at 40 (0.92 against 0.72) and 80 |

## 7. Times

A whole process with its start, for 300 families once, or one request five times. Medians of seven rounds in ms, ranges in brackets. Starting and stopping take 0.8 ms.

| Request | Direct at once | The option | By region from the start | Client first, then by region | Ordinary alone | CA37R |
| --- | --- | --- | --- | --- | --- | --- |
| The first held-out families, credit 0 | 10 (8–11) | 57 (50–65) | 107 (95–137) | 104 (98–136) | 67 (65–88) | 54 (52–66) |
| The first held-out families, credit 40 | 93 (86–124) | 134 (130–183) | 206 (181–243) | 231 (211–294) | 207 (190–260) | 235 (230–297) |
| The first held-out families | 138 (125–183) | 179 (170–218) | 249 (220–304) | 392 (350–471) | 251 (243–295) | 519 (499–648) |
| Fresh: as before | 93 (90–131) | 147 (132–158) | 177 (168–223) | 242 (237–299) | 187 (166–222) | 310 (293–386) |
| Fresh: low overlap | 340 (331–478) | 584 (578–789) | 590 (574–815) | 834 (818–908) | 625 (589–678) | 814 (775–929) |
| Fresh: containment | 111 (107–163) | 197 (150–214) | 220 (206–286) | 117 (97–143) | 84 (81–112) | 90 (85–120) |
| Fresh: repeated images | 85 (84–124) | 119 (115–157) | 273 (261–389) | 313 (269–366) | 265 (240–339) | 303 (252–363) |
| Fresh: large hidden chains | 374 (352–399) | 508 (468–660) | 555 (532–617) | 2,868 (2,807–3,727) | 2,732 (2,596–3,653) | 3,348 (3,207–3,846) |
| Fresh: separate regions in sight | 1,779 (1,720–2,413) | 2,467 (2,304–3,255) | 1,578 (1,528–2,001) | 5,083 (4,907–5,850) | 4,991 (4,920–5,807) | 5,539 (5,219–6,349) |
| Fresh: separate regions behind hidden names | 1,906 (1,761–2,181) | stopped | stopped | 8,409 (8,260–9,867) | 8,734 (8,225–11,053) | 8,887 (8,467–13,866) |
| 24 blocks in 16 regions | 20 (14–22) | 9 (9–13) | 7 (6–9) | 7 (6–9) | 6 (5–8) | 6 (5–10) |
| 12 rings | 72 (66–121) | 80 (75–87) | 59 (53–87) | 248 (208–286) | 237 (190–326) | 292 (284–379) |
| 12 fives in which four share something | 81 (79–115) | 164 (147–210) | 100 (97–144) | 559 (415–837) | 650 (589–806) | 438 (410–609) |
| 16 fours with a common triple | 25 (22–33) | 33 (23–35) | 30 (29–38) | 64 (56–89) | 38 (34–48) | 61 (59–80) |
| The same with long hidden names | 74 (70–109) | 100 (84–141) | 143 (136–176) | 1,133 (1,082–1,490) | 1,029 (1,016–1,299) | 1,098 (1,053–1,169) |
| 9 blocks that all share something | 123 (115–174) | 137 (118–170) | 124 (116–171) | 189 (154–235) | 43 (39–56) | 203 (188–279) |
| 12 rings behind long hidden names | 138 (131–186) | 174 (159–230) | 1,692 (1,682–1,897) | 2,210 (2,113–2,856) | 2,103 (2,032–2,321) | 2,301 (2,199–2,962) |
| 11 blocks that all share something | 725 (655–952) | 680 (662–940) | 687 (660–795) | 796 (771–948) | 116 (108–163) | 937 (910–1,243) |
| 15 blocks that all share something | stopped | stopped | stopped | stopped | 607 (577–770) | stopped |

- **Solves are cheap, and what surrounds them isn't.** For regions in sight the option needs a tenth of the solves and takes longer. Finding the hints, the ledger and the regions costs more than the empty solves it saves.
- **With no credit at all** the 300 held-out families take 10 ms for direct counting and 57 ms for the option. That is the setup.
- **The option does its opening twice,** once to choose and once in the client. Sharing it could at best bring regions in sight to the 1,578 ms of the third column, 0.89 of direct counting. The other classes would still be over the limit, since there the time is spent before anything is known to be separate.
- **Where the option helps by itself:** nowhere by the rule. By region from the start is faster for some single requests with regions in sight, such as 24 blocks in 16 regions (7 against 20 ms).
- **15 blocks that all share something** were stopped at 10 s for every way that ends with direct counting, and only known to be slower than that. Ordinary alone takes 607 ms and gives limits that don't meet. Solves double with each such block, so a credit is needed in any case.
- **Live data** is at most 12 MB.

**What one request does,** counted by GHC ([`work.txt`](../../agda/ca38k/work.txt)). Single blocks are counted here, and they cost no credit.

| With enough credit | Way | Solves of two or more | All solves | Conditions taken in |
| --- | --- | --- | --- | --- |
| 24 blocks in 16 regions | Direct at once | 276 | 300 | 4,944 |
|  | The option | 0 | 24 | 128 |
| 12 rings | Direct at once | 1,188 | 1,236 | 22,756 |
|  | The option | 132 | 228 | 3,252 |
| 12 rings behind long hidden names | Direct at once | 1,188 | 1,236 | 25,108 |
|  | Client first, then by region | 1,308 | 1,404 | 142,636 |

**Method.** The pinned Agda with its own GHC flags. One warm-up, then seven rounds in mixed order, a new process each time, and nothing else on the machine. In the warm-up a process is stopped after 10 s. What was stopped there isn't measured again and is reported as stopped, so only known to be slower. The rounds themselves have no such limit, and two samples in them took 11 and 14 s. Live data were measured in one more run each, with GHC's option `-G1` and frequent collections to the end. All requests and ranges are in [`times.txt`](../../agda/ca38k/times.txt), samples in [`raw.csv`](../../agda/ca38k/raw.csv).

## 8. Limits

- **The families are random.** How often users' unions look like one class or another isn't known, and the answer for containment and regions in sight depends on it.
- The limits, the credit and the bound on solves are proved. Time, allocation and live data are only measured.
- **One change after the pin:** the check that some five blocks share what CA37R says took many minutes with 65 blocks. It was replaced by an equal one that stops early, and the sample was started again. Policies, seeds, classes and the rule are as pinned. The count of all solves in `work.txt` was added later too.
- CA37R's repeated solves aren't counted here. CA37R's own report has them.

## 9. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| A copy of `Controls` with one wrong number, by the audit's list of roots | Refused, so the closed proofs are still checked |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca38k/run.py check known'`, then `fresh`, `work`, and `measure 7 agda/ca38k/raw.csv` | As in sections 5 to 7. By hand, not in CI. Run with programs that were built once beforehand |
| `mypy --strict agda/ca38k/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca38k/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base ee6f58ca…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 to 7 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 10. Recommendation

1. **For the number, call CA37G's direct count at once, with a credit.** It is landed, and nothing new is needed.
2. **For good limits with a small credit, run the ordinary client first,** and give direct counting what is left (`after k` with the whole credit as k).
3. **Don't offer the option by name.** It misses the rule that was set for it.
4. **If separate regions turn out to be common,** try a splitter by position that needs no ledger. The saving in solves is there, and only its setup eats it up.

No decision of Tim's is needed for this step to land.
