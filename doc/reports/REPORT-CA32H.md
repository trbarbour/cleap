# Report: step CA32H (a few kept levels of the halved blocks)

28 December 2026 · Claude for Timothy Barbour · Brief: CA32H in `doc/TASK-AGDA-CA32.md` (PR 1315) · Builds on [CA31T](REPORT-CA31T.md) and [CA31H](REPORT-CA31H.md) · Trace [`doc/trace/CA32H.md`](../trace/CA32H.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32H/`](../../agda/clients/CA32H), [`agda/test/refused/CA32H/`](../../agda/test/refused/CA32H), [`agda/ca32h/`](../../agda/ca32h)

## 1. Answer

**Two kept levels are enough to answer close rows as fast as with everything kept, and the memory stays small for distant ones.** 512 blocks, 64 requested keys, chunks of 16 numbers, ms and largest live MB:

| | CA31T's one index | What GHC keeps by itself | The first 2 levels | **2 levels where the numbers part** |
| --- | --- | --- | --- | --- |
| 255 neighbours and row 0 | 318 · 6.90 | 135 · 6.05 | 184 · 6.14 | **114 · 4.82** |
| 256 far apart | 807 · 14.9 | 845 · 155 | 689 · 14.2 | **679 · 14.2** |
| The first 128 and the last 128 rows in turn | 292 · 6.26 | 129 · 5.36 | 185 · 5.49 | **119 · 4.33** |

**No reply changes,** with any number of levels, any numbers and any chunks. That is proved. So is the size of what is kept: with `d` levels at most 2^d − 1 places with both halves, and fewer than 2^(d+1) lists of blocks.

**Which levels are kept matters more than how many.** The first ones, as the brief can be read, save almost nothing in the count of work: close rows part at the last of 64 keys, not at the first. The tree that follows the numbers needs 10 times fewer steps.

**A large part of the gain needs no level at all.** CA31T makes the first list of blocks again for each chunk. Keeping only that list already gives 187 ms instead of 318 for the neighbours, and 698 instead of 807 far apart.

## 2. What it does

To find a row by its number, CA30H chooses one requested bit after the other. Each choice halves the rows: the blocks that allow the bit `false` go left, the others right, or both. For each chunk of numbers CA31T starts from the root again.

Here a tree goes from chunk to chunk. It has three kinds of steps:

| Step | What it keeps |
| --- | --- |
| Both halves | The number of rows on the left, the list of blocks that are left there, and both halves. It uses up one of the `d` levels |
| One half | The number of rows on the left, and one half |
| End | The list of blocks that are left there |

- **`with-top-levels d`** keeps the first `d` levels, the same tree for all chunks. A half is made when a chunk first asks for it.
- **`with-following-levels d`** changes the tree with each chunk. Where all numbers go one way, the level is passed. Where they part, both halves are kept, or the tree ends if no level is left. A half that a chunk doesn't use stays. One number alone isn't followed. Each tree is made for the numbers of the chunk and of the one before.

What isn't in the tree is halved anew and dropped after the chunk.

## 3. What is proved

They hold for every request, plan, fuel, list of first decisions, size of the chunks and `d`, also 0 or more than there are keys.

| Statement | Name |
| --- | --- |
| **Both ways give the replies of CA31T's `with-one-index`** | `top-levels-exact`, `following-levels-exact` |
| So they are the search's own successes with these numbers | `top-levels-successes`, `following-levels-successes` |
| The same for every cut into chunks, and from any tree that fits the blocks | `steady-exact`, `following-exact` |
| Every way to make, lower or change a tree gives one that fits | `first-fit`, `followed-fits`, `lowered-fits`, `updated-fits` |

**What is kept,** without the index, the blocks' own contents and the replies, for `k` requested keys and `n` blocks:

| Part | At most | Name |
| --- | --- | --- |
| Levels with both halves | 2^d − 1, for every value of the type | `kept-halvings` |
| | and for a tree with `r` keys below it 2^r − 1 | `few-halvings` |
| Levels with one half | 2^d · k | `kept-passed` |
| Blocks in all lists together | (2^(d+1) − 1) · n | `kept-entries` |

The first and the last limit are reached (`limits-reached`). These are numbers of parts. That GHC keeps no more isn't proved. Section 5 measures it.

## 4. Controls

- **`all-cuts`:** 0, 1, 2 and 5 levels for two keys, with every cut of a list that has a repeat and misses.
- **`all-repeated`:** repeated names, first decisions and too little fuel.
- **`close-rows`:** two neighbours pass three levels and part at the last.
- **`in-turn`:** the first rows, the last rows, the first again. One level keeps both ways. Without one the tree ends at the root.

**Wrong on purpose:**

| Wrong | What happens | Name |
| --- | --- | --- |
| A tree from the search without its first decisions | A row that the decisions exclude | `stale-fails`, refused `OtherBlocks` |
| Both halves twice on one way with one level allowed | The type refuses it | Refused `TooManyLevels` |
| The tree is taken to forget the way that the last chunk didn't use | It has three lists, not one | Refused `OneWay` |

Each has a right neighbour next to it. 14 faults planted in `Levels.agda`, `Pages.agda` and `Size.agda` were each refused. Three of them would change the work and not the replies.

## 5. Compiled

**5,760 queries agree** with an account in Python that follows every assignment on its own: all together, and in chunks of 1, 2, 3 and 9, with 0, 1, 2 and 9 levels in both ways. The trees of the second way were measured after each chunk and are within the proved limits.

**Two plans.** Both have 512 blocks from nine splits, and 64 requested keys. In the first the splits are on the last nine keys, so nearly all blocks have rows on every way down to there. This is CA31T's plan. In the second they are on the first nine, so each choice halves the blocks too.

**Labels looked through to make halves,** counted by GHC, in chunks of 16, in thousands:

| Plan, numbers | Whole batch | One index | First levels: 0, 1, 2, 4 | Where numbers part: 0, 1, 2, 4 |
| --- | --- | --- | --- | --- |
| Last keys, 255 neighbours and row 0 | 118 | 1,444 | 1,444, 1,428, 1,405, 1,359 | 1,452, 320, **147**, 133 |
| Last keys, 256 far apart | 6,570 | 7,232 | 7,232, 7,217, 7,194, 7,107 | 7,240, 7,210, 7,196, 7,085 |
| Last keys, first and last 128 in turn | 90 | 1,397 | 1,397, 1,381, 1,358, 1,312 | 1,405, 560, **327**, 326 |
| First keys, 255 neighbours and row 0 | 4.1 | 49.5 | 49.5, 34.2, 22.6, 13.9 | 57.8, 11.0, **7.3**, 6.9 |
| First keys, 256 far apart | 38.7 | 111.6 | 111.6, 96.3, 80.8, 54.2 | 119.9, 104.5, 89.2, 59.6 |
| First keys, first and last 128 in turn | 3.8 | 47.0 | 47.0, 31.7, 20.1, 11.4 | 55.2, 22.0, **13.0**, 13.0 |

CA31T also puts 524,288 labels aside for its first list, 32,768 for each of 16 chunks. The new ways do it once.

**Whole time in ms and largest live data in MB,** median of seven rounds:

| Plan, numbers | One index | First levels: 0 | 1 | 2 | 4 | Where numbers part: 0 | 1 | 2 | 4 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Last keys, 255 neighbours and row 0 | 318 · 6.90 | 219 · 6.11 | 190 · 6.12 | 184 · 6.14 | 184 · 6.17 | 187 · 6.11 | 118 · 5.45 | 114 · 4.82 | 118 · 4.83 |
| Last keys, 256 far apart | 807 · 14.9 | 698 · 14.1 | 670 · 14.1 | 689 · 14.2 | 683 · 14.3 | 705 · 14.1 | 694 · 14.2 | 679 · 14.2 | 682 · 14.4 |
| Last keys, in turn | 292 · 6.26 | 184 · 5.46 | 189 · 5.48 | 185 · 5.49 | 184 · 5.51 | 186 · 5.46 | 177 · 4.33 | 119 · 4.33 | 120 · 4.34 |
| First keys, 255 neighbours and row 0 | 166 · 5.11 | 64.1 · 4.30 | 65.8 · 4.30 | 63.3 · 4.30 | 61.5 · 4.30 | 67.1 · 4.30 | 66.7 · 4.30 | 64.1 · 4.30 | 66.0 · 4.30 |
| First keys, 256 far apart | 173 · 5.51 | 76.1 · 4.49 | 73.4 · 4.50 | 74.5 · 4.51 | 80.6 · 4.53 | 79.2 · 4.49 | 75.0 · 4.49 | 84.3 · 4.51 | 73.7 · 4.53 |
| First keys, in turn | 157 · 5.05 | 62.8 · 4.23 | 62.7 · 4.23 | 64.0 · 4.23 | 60.7 · 4.23 | 64.3 · 4.23 | 65.2 · 4.23 | 62.7 · 4.23 | 66.3 · 4.23 |
| 32 blocks, last keys, 2,048 far apart | 376 · 2.67 | 357 · 2.61 | 352 · 2.61 | 357 · 2.61 | 359 · 2.62 | 350 · 2.61 | 348 · 2.61 | 353 · 2.62 | 363 · 2.62 |

- **For the second plan the first list is all that matters.** Everything after it is within noise, since few labels are left to save.
- **Distant rows stay distant.** Each number needs its own halves, and a bounded tree can't have them. The memory stays at a tenth of what GHC keeps by itself.
- **More than two levels win nothing here,** and with no limit (64) neither the time nor the memory of these loads gets better: 119 ms · 4.90 MB for the neighbours, 688 · 16.5 far apart.
- **The first reply doesn't wait for the tree.** It comes after 66 to 73 ms for the first plan, 42 to 50 for the second and 9 to 10 for 32 blocks, in all ways. Three medians are higher (up to 108 ms), with ranges that show other load on the machine.

**Chunks of one number,** for the first plan, with 4 levels:

| | One index | First levels | Where numbers part |
| --- | --- | --- | --- |
| 255 neighbours and row 0 | 2,213 · 5.52 | 429 · 4.81 | **120 · 4.73** |
| 256 far apart | 1,945 · 5.25 | 351 · 4.59 | 358 · 4.73 |
| In turn | 2,101 · 5.53 | 429 · 4.79 | 447 · 4.73 |

So a reader that asks for one row at a time loses nothing against chunks of 16, if the rows are close. If two distant groups take turns with single numbers, the last two numbers always part at the first key, and the tree learns nothing more.

**How it was measured.** The driver prints each reply when it is ready and drops it, so nothing holds the replies. Seven rounds, interleaved, after a warm-up, with a new process each time. Starting and stopping take 0.74 ms. The machine was shared: CA31T's own lines are about 1.6 times slower than in its report, and single rounds are up to twice the median. Counts, allocation and live data don't depend on that. Limits of 60 s and 2 GB weren't reached, and every output was compared. Ranges are in [`times.txt`](../../agda/ca32h/times.txt), counts in [`recorded.txt`](../../agda/ca32h/recorded.txt), samples in [`raw.csv`](../../agda/ca32h/raw.csv).

## 6. Limits

- **A way that was once kept stays,** also if no chunk uses it any more. A reader that moves on to other rows can use up its levels on old ones. Row 0 among the neighbours costs one that way.
- **Large live data are mostly the solved blocks and the current chunk,** not the tree. For plans with 32 blocks the tree makes no difference that can be seen.
- **Every timed request has 64 keys.** With few keys there is less to pass.
- **That chunks share the tree and the first list, and nothing else, rests on how GHC compiles it.**
- **Live memory is one run of a collector that runs often,** not the space that a normal run takes from the system.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca32h/run.py record'`, then `measure 7 agda/ca32h/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca32h/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca32h/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base be9e3a710e05983cd126d2d6187236abf04083e6`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for section 5 only:** the reader of requests, the driver, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `with-following-levels 2 15` instead of CA31T's `with-one-index 15`** for long lists of row numbers. It had the lower median time in every case here, and less live memory.
2. **Don't use the first levels.** They are simpler, and with many requested keys they save little.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
