# Report: step M133 (ask if a divided row is new before its line is made)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1017.md`, M133 (PR 1033) · base: main d6dcdf9a6a772216f3024df88c2bca27dafd68fc, Lean 4.36.0 · theory: `Cleap/Bridge/M133First.lean` · tests: `Cleap/Tests/M133Tests.lean` · measurement: `scripts/m133` · trace: `doc/trace/M133.md`

**If step M51's finder is adopted, it should ask first.** The search is the same in every detail, and it is faster wherever there is much to divide.

- **Proved:** both orders give the same reply with the same evidence, the same archive, the same facts and evictions (`rounds_same`, `orders_same`).
- **Time, with 60 active facts:** 0 to 8% less in eight of nine sets, and 57% less where coefficients go up to 60. **With 15 facts:** 0 to 27% less, and 47% less with the large coefficients.
- **Why:** 58% of all divisions give nothing new. For each of them step M51 copies the whole archive, adds a line or two, and throws the copy away.
- **No set gets slower.** Searches without a division take the same time.
- **One rule fixed before failed in the first run**: that of the slowest cases, in one set of 19 searches. In the second run it held. It is noise, as section 3 shows.
- The gain is small in absolute terms: at most 51 ms in one search, and less than 1 ms in 95% of them.

No rule, table, command or default is changed. No command uses step M51's finder today.

## 1. What is compared

The finder divides every active fact by each number from 2 to its largest coefficient. For each division there are three things to do.

| Order | |
| --- | --- |
| `line`, step M51's | **make** the lines of the archive, **ask** if an active fact implies the row, give the row its **place** |
| `look` | **ask**, **make**, **place**. To ask, the row is worked out from the fact alone |
| `twice` | ask, and then call step M51's code, which asks again. A patch of one line would do this |

| Theorem | |
| --- | --- |
| `add_eq` | step M51's `State.add` is these three things, so `line` is step M51 |
| `divideBy_same` | one division gives the same state in each order. It rests on step M119's `cut_gives` and `idle`, as `try_spec` does |
| `vain` | **what `line` makes for nothing**: the archive with one or two lines more |
| `pass_spec`, `rounds_same`, `orders_same` | so for a round, and for the whole search |
| `resume_same`, `leave_same` | so after an edit of the guards, and after a fact was left out |

| Design choice | Instead of | Why |
| --- | --- | --- |
| One loop, with the order as an argument | two finders | nothing else can differ, and one proof does for all |
| `look` doesn't ask again before it gives the row its place | step M119's `try_`, which does | then the order is the only difference. `twice` shows what asking again costs |
| Nothing is remembered | step M119's table | the brief asks for this effect alone |

## 2. The cases of the brief

All of this is run by the kernel.

| Case | What happens | Test |
| --- | --- | --- |
| no divisions | nothing to do in any order | `no_division` |
| **eleven divisions for nothing** | the same state as before in each order | `all_vain` |
| a row that isn't new | `line` makes two lines, one of them the archive's, and keeps none | `again` |
| a new row | the same work in each order | `fresh` |
| evictions; no room for a fact; no room for a line | the same facts go, and the same is noted. A row that isn't new is never charged | `eviction`, `no_room`, `no_archive` |
| an edited state | the same facts in each order | `replaced` |
| **wrong:** asking the facts from the start of the round | the same row gets two lines | `start_facts` |
| **wrong:** a row that isn't the one in the archive | the orders differ. `divideBy_same` asks for this | `other_row` |

## 3. The measurement

Nine sets of requests, four of them new, with 7,003 edited states for each limit. Compiled code, median of five. The time and the objects of `line` are 1. **Pass** is all divisions of a search by themselves.

| Set | 60 facts: vain | time | objects | pass, time | 15 facts: vain | time | objects | pass, time |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `near` | 93% | 0.95 | 0.95 | 0.31 | 57% | 0.88 | 0.88 | 0.51 |
| `near2` | 96% | 0.92 | 0.91 | 0.27 | 47% | (0.86) | 0.87 | 0.60 |
| `crowded` | 88% | 0.97 | 0.96 | 0.46 | 39% | 0.89 | 0.89 | 0.68 |
| `coupled` | 81% | 0.95 | 0.94 | 0.45 | 60% | 0.84 | 0.84 | 0.51 |
| `small` | 80% | 0.94 | 0.94 | 0.47 | 80% | 0.94 | 0.94 | 0.47 |
| `units`, no divisions | | 1.00 | 1.00 | | | 1.00 | 1.00 | |
| `twos` | 66% | 0.99 | 0.99 | 0.69 | 62% | 0.99 | 0.99 | 0.72 |
| `nines` | 82% | 0.92 | 0.92 | 0.43 | 61% | 0.73 | 0.75 | 0.49 |
| **`sixties`, many divisions** | 95% | **0.43** | 0.50 | 0.24 | 62% | (0.53) | 0.53 | 0.48 |

**The rules fixed before the first run:**

| Rule | First run | Second run |
| --- | --- | --- |
| R0, step M51's own rounds take 0.97 to 1.03 of the time of `line` | **not met in two of 18**: `near2` and `sixties` with 15 facts, 0.969 | not met in `near2`, 0.969 |
| R1, in no set more than 1.01 of the time, and no more objects | met | met |
| R2, at most 0.95 of the time in half of the 18 | met, 11 | met, 11 |
| R3, the 95th percentile of the cases of 0.1 ms or more is at most 1.05 | **not met in one of 18**: `twos` with 60 facts, 1.07 | met |
| R4, `twice` is within 0.01 of `look` everywhere | **not met**, up to 0.015 more | not met, up to 0.016 |

- **R0:** the times in brackets can't be claimed by this rule. Step M51's own rounds are a little faster than `line` when archives are long, perhaps because `line` keeps the state of each round for the timing of the pass. Against step M51's own rounds `look` takes 0.89 and 0.55 in these two sets. The objects aren't in doubt: they are the same in each run.
- **R3:** the set has only 19 such cases, and one that sets the percentile has no division at all, so that both orders run the same code. Among all 620 cases of 0.1 ms or more without divisions, `m51` against `line` has the same 95th percentile as `look` against `line`, 1.05. By the letter of the protocol the first run doesn't recommend `look`. I recommend it because of the second run and this comparison.
- **Expected, and wrong:** the pass should have gained more with a longer archive. It doesn't: below 10 lines it takes 0.46, below 50 0.49, below 200 0.37, and above that 0.57. A long archive makes the lines of a new row dearer as well. **What decides is the share of vain divisions**: the pass takes 0.84 where less than a quarter are vain, 0.46 where half to three quarters are, and 0.26 where more than 90% are. I looked at this only afterwards.
- **Losses:** one case in 14,006 makes more objects (336 of 181,000), a search where all 56 divided rows were new and there was no room left in the archive.
- **Lines:** 92 million lines were made for the 174,884 vain divisions, most of them copies.

## 4. What this suggests

- **P1. If step M51's finder is adopted, take `look`** and not `twice`. Both have the proof. `twice` is one line, and costs up to 1.6% more.
- **P2. The archive as a list is what makes a line dear.** With one that grows without a copy most of this gain would go, and new rows would get cheaper too. That is a larger change, and I haven't tried it.

## 5. Checks, and what is open

**Commands:** `lake build Cleap.Tests.M133Tests`; `scripts/m133/run.sh DIR` (13 minutes after `lake build`). `PROTOCOL.md` was committed before the first run. `recorded.txt` is that run, with the rules of the second one. All counts and objects were the same in both.

| What | By |
| --- | --- |
| The same reply, evidence, archive, facts and counters | the theorems, and a comparison with step M51's rounds in every case |
| The archive | step M23's check, in every case |
| The lines made for nothing | counted in Lean, and held against the bounds of `vain` in `first.py` |

- The requests are generated. How many real queries have large coefficients isn't known.
- The bounds of the simplex method also make their lines before they ask. Their row isn't known without the sum, so the same trick would need the sum first. This wasn't looked at.
- **First unmet obligation:** nothing here says how much memory is freed sooner. Objects are counted when they are made.
