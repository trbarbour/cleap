# Report: step CA33H (kept branches that nobody uses give way)

29 December 2026 · Claude for Timothy Barbour · Brief: CA33H in `doc/TASK-AGDA-CA33.md` (PR 1378) · Builds on [CA32H](REPORT-CA32H.md) · Trace [`doc/trace/CA33H.md`](../trace/CA33H.md) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Sources [`agda/clients/CA33H/`](../../agda/clients/CA33H), [`agda/test/refused/CA33H/`](../../agda/test/refused/CA33H), [`agda/ca33h/`](../../agda/ca33h)

## 1. Answer

**Branches that recent chunks don't use can be given up without changing any reply, and the kept lists get up to three times shorter. The time gets better in one case only.** 512 blocks with splits on the last of 64 keys, median ms and most blocks in the kept lists. The new rule here looks at three earlier chunks (seven rounds):

| Request | No kept level | CA32H, 2 levels | **With the new rule, 2 levels** |
| --- | --- | --- | --- |
| A window that moves over 16 regions | 390 | 165 · 3,584 | 151 · 1,968 |
| Two regions, a chunk of 16 each in turn | 396 | 146 · 1,880 | 160 · 1,234 |
| 256 neighbours and one far row once | 241 | 112 · 1,824 | 113 · 1,313 |
| Two regions, **one row** each in turn | 913 | 226 · 1,536 | **163 · 648** |

Only the last difference in time is larger than the noise. The live memory hardly changes (4.3 to 5.2 MB), since most of it is the solved blocks and not the tree.

**The rule can also cost work.** A list that is given up is also a place to start from. If a region comes back after more chunks than the rule looks at, up to 2.9 times as many labels are looked through as with CA32H.

So CA32H's client stays the right one for chunks of 16. The new rule is for readers that ask for single rows from a few places, and where the size of the tree matters.

## 2. The rule

It has three numbers besides the size of a chunk:

| Number | Meaning |
| --- | --- |
| `d` | How many levels with both halves are allowed on each way down, as in CA32H |
| `w` | How many earlier chunks count, besides the present one. These are the window |
| `u` | How many of the window's numbers a half needs to be kept |

For each chunk the tree is gone through once with the window's numbers. At a level with both halves:

- If both halves get `u` numbers, both stay.
- If one does, the other half is dropped, with the list of blocks at this level. The level is passed from then on, and one more is free below it.
- If none does, the tree ends here, with the list.

A level that was passed gets both halves again when both are used. If no level is free, the tree ends there. With `u` = 2 one far row among neighbours gets no branch.

## 3. What is proved

For every request, plan, fuel, first decisions, cut into chunks, and all `d`, `w` and `u`:

| Statement | Name |
| --- | --- |
| **The replies are those of the selector without a kept level** | `replacement-exact`, `replacing-exact` |
| So they are the search's own successes with these numbers | `replacement-successes` |
| Growing, dropping and freeing a level each give a tree that fits its blocks | `grown-fits`, `renewed-fits`, `raised-fits` |
| **After a chunk each half of a kept level has its `u` uses in the window** | `renewed-used` |
| No more than `w` chunks are carried on | `carried` |

**Limits for what is kept:**

| Part | At most | Name |
| --- | --- | --- |
| Levels with both halves, `h` of them, for a window of `n` numbers | `h` = 0, or (`h` + 1) · `u` ≤ `n`. **New** | `few-after` |
| The same | 2^`d` − 1, as in CA32H | `by-type` |
| Levels passed, blocks in all lists | CA32H's 2^`d` · keys and (2^(`d`+1) − 1) · blocks | CA32H's `kept-passed`, `kept-entries`, for any tree of this type |

With chunks of `s` numbers `n` is at most (`w` + 1) · `s`. The new limit depends on what was asked lately, and never on how many regions were visited before. For `u` = 0 it says nothing.

## 4. Controls

- **`all-cuts`:** six rules on every cut of a list with a repeat and misses.
- **`one-way`:** after a move to other rows CA32H's tree has three levels with both halves, two of them for old rows, and seven lists. The new one has one, where the new rows part, and three.
- **`far-row`:** the way to one far row is there with `u` = 1, and not with `u` = 2.
- **`in-turn`:** two pairs of rows in turn, both ways stay.
- **`limit-reached`:** eight numbers and `u` = 2 give three levels with both halves, the most the limit allows. With `u` = 1 there are seven, again the most.

**Wrong on purpose:** a tree that drops the half that is used, with the other half's blocks in its place, doesn't find a row that exists (`wrong-half`, refused `OtherHalf`). With `u` = 1 the limit for `u` = 2 is false (refused `TooFewUses`). Each has a right neighbour next to it. Twelve faults planted in `Policy.agda` and `Pages.agda` were each refused. Two of them change what is kept and no reply: a branch that is never dropped, and a window that is one chunk too long.

## 5. Work

**5,760 queries agree** with an account in Python that follows every assignment on its own: in chunks of 1, 2, 3 and 9, with 0, 1, 2 and 9 levels and seven rules. The largest tree of each run is within the limits.

**Labels looked through to make halves,** in thousands, counted by GHC, with chunks of 16 and splits on the last keys. The columns name `w` and `u`, with two levels:

| Request | None | CA32H | 1, 1 | 1, 2 | 3, 1 | 9, 1 |
| --- | --- | --- | --- | --- | --- | --- |
| A window that moves | 1,058 | 692 | 571 | 578 | 568 | 660 |
| Two regions in turn | 1,055 | 234 | 488 | 490 | 287 | 233 |
| Three regions in turn | 997 | 430 | 978 | 1,260 | 492 | 329 |
| 256 neighbours and one far row | 652 | 111 | 108 | 177 | 107 | 110 |
| 15 neighbours and a far row in each chunk | 1,050 | 193 | 218 | 250 | 161 | 163 |

- **The window must be longer than the time after which a region comes back.** Three regions with one earlier chunk are the bad case: almost no labels are saved against no kept level. From three earlier chunks on it is near CA32H, and with nine better.
- **Why a drop costs:** the lists of blocks are kept only where both halves are, and at ends. A region goes on 16 rows with each visit. When the old half gives way its list goes too, and the next branch above it starts from a list much nearer to the first key.
- **`u` = 2 isn't better than 1** in these requests. It keeps a lone row out, and with it a list that would have helped later.

**What the decision costs.** Every number of the window is compared at every level of the tree, and so are CA32H's. In thousands of comparisons, for the two regions: CA32H 117, the rule 119 with one earlier chunk, 227 with three and 498 with nine. Counting uses adds 11 to 16. These are small steps, but nine chunks cost 51 MB more allocation (243 to 294).

**One row in each chunk,** two regions in turn, two levels:

| | Labels, thousands | Comparisons for the choice | Allocated MB | ms (range) |
| --- | --- | --- | --- | --- |
| No level | 4,157 | 0 | 1,311 | 913 (824-960) |
| CA32H | 4,060 | 762 | 437 | 226 (208-384) |
| Three earlier chunks, `u` = 2 | 1,948 | 63,034 | 265 | **163 (142-193)** |
| Seven earlier chunks, `u` = 2 | 3,728 | 123,476 | 385 | 248 (207-309) |

CA32H named this case as its limit: a tree for two numbers learns only that they part at the first key. With three earlier chunks each region has two numbers in the window, and the tree follows both. With seven there are four numbers for each region. They part earlier, so I think that more is left to do below.

## 6. Times

**All medians in ms,** chunks of 16, two levels:

| Request | None | CA32H | 1, 1 | 1, 2 | 3, 1 | 9, 1 |
| --- | --- | --- | --- | --- | --- | --- |
| Last keys, a window that moves | 390 | 165 | 160 | 162 | 151 | 177 |
| Two regions | 396 | 146 | 159 | 162 | 160 | 163 |
| Three regions | 387 | 150 | 155 | 185 | 152 | 158 |
| One far row once | 241 | 112 | 105 | 115 | 113 | 114 |
| A far row in each chunk | 257 | 114 | 116 | 106 | 105 | 115 |
| First keys, a window that moves | 272 | 74.7 | 75.3 | 76.4 | 79.0 | 77.7 |
| Two regions | 259 | 74.3 | 79.6 | 77.0 | 82.2 | 88.7 |
| Three regions | 225 | 76.7 | 76.7 | 77.0 | 93.6 | 84.3 |
| One far row once | 148 | 60.8 | 58.9 | 60.3 | 58.8 | 70.4 |
| A far row in each chunk | 155 | 63.7 | 63.7 | 64.1 | 61.4 | 67.3 |

- With splits on the first keys there are few blocks left to look through, and the rule only costs. That holds for single rows too: 60.5 ms with CA32H, 56.0 with three earlier chunks and 62.7 with seven, all within noise.
- Four levels win nothing over two (`times.txt`).
- The first reply comes after 61 to 84 ms (last keys) and 40 to 52 ms (first keys) in all ways.

Seven rounds, interleaved, after a warm-up, a new process each time. Starting and stopping take 0.66 ms. The machine was shared, and single rounds are up to twice the median, so differences under about 15% say nothing. Counts and allocation don't depend on that. Live data were measured in one further run with frequent collections. Limits of 60 s and 2 GB weren't reached, and every output was compared. Ranges are in [`times.txt`](../../agda/ca33h/times.txt), counts in [`recorded.txt`](../../agda/ca33h/recorded.txt), samples in [`raw.csv`](../../agda/ca33h/raw.csv).

## 7. Limits

- **The window is fixed for a run.** A good one depends on how often a region comes back, which the rule doesn't learn.
- **A half that gives way takes its list with it.** A tree that keeps a few lists on passed levels could avoid the way back. It needs a new kind of step beside CA32H's three, with its proofs. I haven't tried it.
- **That these numbers of blocks are what GHC keeps** isn't proved. The live data are nearly the same in all ways.
- Every timed request has 64 keys and 512 blocks.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca33h/run.py record'`, and `measure 7 agda/ca33h/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca33h/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca33h/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory` with this base, and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

After the recorded run seven of its lines were only worded differently, in `run.py` and `recorded.txt` alike.

**Trusted for sections 5 and 6 only:** the reader of requests, the driver, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Keep CA32H's `with-following-levels 2 15` for chunks of 16.** The rule wins no clear time there.
2. **For single rows from a few places use `with-replacement 2 3 2 0`:** two levels, three earlier chunks, two uses. The window should be about twice the number of places.
3. **CA33T can use either.** Both have the replies of the same selector, so its proof doesn't depend on the choice.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
