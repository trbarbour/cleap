# Report: step M40 (results found by splitting, without exporting a split)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-625.md`, M40 (PR 654) · base: main c353322, Lean 4.36.0 · searches and check: `Cleap/Bridge/M40Point.lean` · tests: `M40Tests.lean` · measurement: `scripts/m40` · trace: `doc/trace/M40.md`

**Splits are worth keeping as a search for results, and nothing but numbers has to leave it.** All 3,078 results that step M34 recovered are recovered again, each checked on the original term. But with equal work a search without splits finds 2,957 of them on the same requests. **Splits are needed where solutions are far from 0.**

- **On step M34's requests** (3,106 that step M30 leaves open) a search through small boxes finds a result after a median of 10 numbers. With as much time as the splits take, it finds 2,957 results against 3,078. With 0.1 ms for each request it is ahead, 2,806 against 1,506.
- **On 800 new requests with constants up to 1,000** the splits find 799 results, and the boxes 340 with equal work and 514 with 100,000 numbers each.
- **The splits don't need step M30's facts for this.** The simplex method alone, with the same splits, finds 3,051 and 799, in 39% and 29% of the time.
- **Eleven of the 3,106 requests still need an exclusion.** Ten have a tree in step M34, and one a derivation by hand. No split helps a client there.

No rule, table, command or default is changed.

## 1. What a search may hand over

| Design choice | Instead of | Why |
| --- | --- | --- |
| `Proposal` has three forms: numbers, "ended" and "a budget is used up" | step M34's reply with its tree | a tree, or a claim that there is no result, can't get out. It has no form |
| `Proposer` is any function from rows to a proposal and its work | a class of trusted searches | the theorems hold for every function, so also for a wrong one |
| The numbers are checked on the **term**, by the checks of the steps M26 (any result) and M21 (one value) | a check on the rows | the rows can leave out what the term needs (`outside`), and a search could get other rows |
| A refusal keeps its reason | "nothing found" | inside the grammar a refusal shows a fault of the search, so it should be seen |

What is proved, for every request and every search:

| Theorem | Says |
| --- | --- |
| `recoverAny_sound`, `recoverValue_sound` | what was found is a result of the original term |
| `recoverAny_of_excl` | where there is no result, none is found |
| `recoverAny_of_rows`, `recoverValue_of_rows` | in the grammar of those steps, numbers that satisfy the rows are never refused |
| `splits_kept` | in that grammar the check loses nothing that step M34 finds |
| `matched_le` | the search without splits never gets more than its share of work |

## 2. The searches

| Search | What it does | Limits |
| --- | --- | --- |
| `splits` | step M34's finder, with everything but the numbers dropped | 0, 1 or 20 splits, 2,000 simplex steps |
| `dive` | the same splits, with the simplex method alone: go to a corner, take it if its numbers are whole, otherwise split | the same |
| `boxes` | step M21's search through boxes, which doesn't split. Here the sides go up to 65,535 | the numbers tried |
| `turns` | the boxes for 200 numbers, and then `splits` | both |

**Equal work.** A simplex step changes every row of a table, and a number tried is put into every row. So I compare at several rates:

- **One number for a step.** Both visit each row once. But a step does more in each, so this favours the splits.
- **Equal time.** On step M34's sets one step took as long as 36 numbers for `splits`, and 15 for `dive`. In the last run these were 35 and 15.

The work of the splits is counted from step M30's stop, because both searches begin there.

## 3. Results

| | Step M34's nine sets | Far: constants up to 1,000 |
| --- | ---: | ---: |
| Requests | 50,093 | 5,000 |
| Left open by step M30 (no split) | 3,106 | 800 |
| A result with one split | 1,617 | 417 |
| **A result with up to 20 splits** | **3,078** | **799** |
| The same by `dive` | 3,051 | 799 |
| **Boxes, equal time with 20 splits** | **2,957** | **340** |
| Boxes, one number for a step | 2,106 | 232 |
| Boxes, equal time with `dive` | 2,863 | 309 |
| Boxes, 100,000 numbers | 3,074 | 514 |
| `turns` | 3,084 | 799 |

Results within a time for each request, after step M30's stop:

| Time | Old sets: 20 splits | `dive` | boxes | Far: 20 splits | `dive` | boxes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0.01 ms | 159 | 197 | 2,150 | 35 | 33 | 238 |
| 0.1 ms | 1,506 | 2,203 | 2,806 | 269 | 549 | 322 |
| 1 ms | 2,720 | 3,005 | 3,005 | 715 | 789 | 397 |
| 10 ms | 3,068 | 3,051 | 3,047 | 799 | 799 | 487 |

**So the answer depends on the requests.** The old sets have small constants and small solutions, which suits a search that begins at 0. Neither search replaces the other: `J:2039` takes the boxes 30 numbers and stays open after 20 splits, and `L:3211` takes one split and has no solution up to 255 (`neither`).

**The far set came late.** I drew it because the old sets favour the boxes. A first trial with another seed had boxes only up to 255, which was unfair to them, and they found 410 of 798. I raised the limit, drew the set again with a new seed, and changed nothing after that.

## 4. Where the 3,078 recoveries and the other 28 requests stand

| Step M34's reply | Requests | Now |
| --- | ---: | --- |
| A point | 3,078 | a result of the term, each a theorem that the kernel accepts |
| Still open | 18 | 14 have a result by the boxes (two of them also by `dive`), 3 by numbers from Z3, and 1 has no result (`E:8912` with its last guard one looser) |
| Excluded by a tree | 10 | no result. "Ended" is all that leaves the search |

**Eleven requests need an exclusion.** For ten the tree of step M34 is evidence, and `last_excl` there is a derivation for the other. Whether the ten have derivations without a split is the question of step M41.

| Cost, all requests together | Search after step M30's stop | Check on the term |
| --- | ---: | ---: |
| The 3,078 recoveries | 1,398 ms, 160,780 steps | 27 ms, on numbers that the term accepts |
| The 28 others | 295 ms, 37,447 steps | none by the splits |

- **The search is the cost, not the check.** Compiled, the check takes a median of 0.008 ms, and the search 0.10 ms.
- **In the kernel a check takes a median of 30 ms** on the old sets, and at most 0.26 s. On the far set the median is 72 ms and the most 6 s. The kernel's time grows with the numbers themselves, since a value is a unary number in the source semantics. The two slowest have numbers above 30,000.

## 5. What is refused

| Case | Reply |
| --- | --- |
| Numbers found after dropping one guard, for every guard of all 3,906 requests | 9,529 fail on the term, and each is refused at the dropped guard. 10,346 are results all the same, and 159 searches found nothing |
| The same by the kernel, for a request with a result and one without | `dropped` |
| Too few or too many numbers, or others (`other_numbers`) | the length, or the guard that fails |
| A result, but not the requested value (`one_value`) | the value that it is |
| A term outside the grammar (`outside`) | "unread". The rows hold, and the term gives no value that the check reads |
| A request known to have no result | nothing is found, by any search at all (`infeasible`). `splits` ends without numbers (`infeasible_open`) |
| A budget one split, one simplex step or one number too small (`budgets`) | "a budget is used up", although there is a result |

## 6. What this suggests

- **P1. For results, use `dive` after step M30's stop**, not the finder of step M34. It loses 27 of 3,078 results and takes about a third of the time, and there is no evidence to keep.
- **P2. Try the boxes first, for about 200 numbers.** From the runs, boxes with 200 numbers and then `dive` would find 3,068 results of 3,106 and 799 of 800. The boxes alone find 2,688 and 293 of them at that limit. I haven't timed this pair, only `turns`.
- **P3. Hand numbers to the command, never a tree.** `answer?` and `accept` take them as they are. The command needs no new kind of evidence for results.
- **P4. Look for exclusions by step M41, not by more splits.** Eleven requests of 50,093 are left.
- **P5. If large numbers matter to a client, the check on the term needs another reading of numerals**, since the kernel took seconds where a number was above 30,000.

All systems are generated. How often users' queries stop step M30, and how large their solutions are, isn't known. That decides between P1 and P2.

## 7. Checks, trusted inputs, and what is open

**Commands:** `scripts/m40/run.sh DIR --z3` (about three minutes, after `lake build`); `M40_DIR=DIR lake lean Replay.lean` in `scripts/m40` (about ten minutes).

| What | By |
| --- | --- |
| Each proposal, and what the term is said to answer | `summary.py`, from the guards in the file, without Lean |
| Requests and fates at 0, 1 and 20 splits are those of REPORT-M34 | `summary.py`, set by set |
| All 3,895 results of `recovered.tsv` (both searches and the three from Z3), as theorems about the terms | Lean's kernel (`Replay.lean`). It refuses the 9,529 wrong lists, and accepts for each that the named guard is the dropped one |
| The searches themselves, on small requests | Lean's kernel (`M40Tests`) |

**Timing:** one container with 4 cores (Xeon, 2.1 GHz) and nothing else running, compiled Lean. For each request the median of seven repeats, with the order of the searches turned round each time. Two whole runs differ by about 25% in time, and agree in everything else.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail` (2,252 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m40/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M40Tests` and required for each theorem of `Replay.lean`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their numbers by other code. **From outside:** Z3 5.5.0 says that the eleven requests have no solution. For ten of them step M34 has theorems, and for the other `last_excl`.

**Open:** nothing is proved about how far `dive` gets. It has no theorem that it hands over only solutions, as `splits_sol` and `boxes_sol` say of the others, and needs none, because the term is asked.
