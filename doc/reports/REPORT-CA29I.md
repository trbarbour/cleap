# Report: step CA29I (one budget for all active sessions)

27 December 2026 · Claude for Timothy Barbour · Brief: CA29I in `doc/TASK-AGDA-CA29.md` (PR 1148) · Builds on [CA28Q](REPORT-CA28Q.md) · Trace [`doc/trace/CA29I.md`](../trace/CA29I.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29I/`](../../agda/clients/CA29I), [`agda/test/refused/CA29I/`](../../agda/test/refused/CA29I), [`agda/ca29i/`](../../agda/ca29i)

## 1. Answer

**Several of CA28Q's sessions can share one budget, and no reply changes.** After each command of any history, all sessions together hold at most the budget (`within-budget`), and there are at most as many sessions as there are slots (`within-slots`). Each number is answered as by CA25F's selection from the start (`as-expected`). This holds for each budget, and for each rule that says who gives up places. Coverage isn't needed.

**Charging shared places to each session is safe, but it can waste most of the budget.** In the third row below, all 32 sessions share 256 places in memory. The budget that lets them do so is 8,192.

| 256 keys, 32 sessions, 64 numbers after the forks | Budget for 8 sessions, nobody gives up | The same, the oldest give up | Budget for 32 sessions |
| --- | ---: | ---: | ---: |
| Cold forks, each asks twice in turn | 312 ms | 360 ms | 186 ms |
| Cold forks, each asks once, then four of them go on | 318 ms | 164 ms | 163 ms |
| One number first, then forks, each asks twice in turn | 270 ms | 334 ms | 15 ms |

**Neither rule is best everywhere.** If a few sessions go on, the oldest should give up their places. If all sessions ask in turn, that rule throws places away just before they are needed.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

A pool has slots, a budget, and sessions with names. The sessions may be about different requests. There are five commands:

| Command | What happens | Declined if |
| --- | --- | --- |
| Open | A session without places | All slots are taken |
| Fork | A second session with the same places. If they don't fit a second time, it begins with none | All slots are taken, or nobody has the name |
| Look up | CA28Q's `request`, with what the others leave of the budget as its limit | Nobody has the name |
| Release | The session is gone, and its charge with it | Nobody has the name |
| Clear | CA28Q's `evict`, for any part of its places | Nobody has the name |

**When places are missing, a rule is asked.** `Policy` is any function from the budget, the places that are wanted, and the names with their charges, to the names that give up all their places. Then the pool compares again. If there is still no room, the number is answered and not kept. So a bad rule costs time, but it can't break the budget or change an answer.

**Two rules are here.** With `keep-all` nobody gives up places. With `oldest-first` the sessions that weren't used for the longest time do, until there is room, and none of them if all others together aren't enough.

**No name is given twice.** A caller that uses the name of a released session is told that nobody has it.

## 3. What is proved

For all requests, fuels and earlier decisions, repeated keys included, any slots and budget, any rule and any history:

| Statement | Name |
| --- | --- |
| **All sessions together hold at most the budget, after each command** | `within-budget`, `history-kept` |
| There are at most as many sessions as slots | `within-slots` |
| **What is told is what an account with names and requests alone says,** with CA25F's `selected` for each number | `as-expected` |
| Two budgets, or two rules, tell the same, but for the word on whether a fork began with places | `same-at-all-budgets` |
| The charge of each session is the number of its places | `Kept.honest`, `held-is` |
| Making room never raises the charge, and keeps the sessions and their names | `roomy-smaller` |
| All names in the pool are smaller than the next one | `Kept.older` |
| The session that is found has the name, and if none is found, nobody has it | `taken-named` |
| While there is room, nobody gives up places, and a number adds just what it wants | `no-one-gives-up`, `lookup-keeps` |
| While there is room, a fork shares its places, and they are charged again | `fork-shares` |
| A release gives back the session's charge and one slot | `release-returns` |

That the places in memory are at most the charge is measured, not proved.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| Four cold forks, with room for the places of two | The same replies with both rules. The first two keep places, or the last two | `many-cold`, `many-cold-places` |
| Three places, then three forks, with room for nine | The third fork begins cold, or the oldest session gives up its places | `hot` |
| Release before reuse, with room for one session | The new session gets the places, and the old name is declined | `released-first`, `not-released` |
| No slot, no budget, numbers past the end, names that nobody has, a budget too small for one number | As stated | `edges` |
| A rule that clears everybody each time | The replies don't notice | `any-policy` |

**Three wrong ways,** each with a passing neighbour:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| A fork that isn't charged for shared places | `free-is-wrong`, `lost-sharing`, `ForksForFree` | Before the fork |
| A name that is given again after a release | `other-request`, `NamesAgain` | The name isn't given again |
| Three sharing sessions charged as one | `SharedOnce` | One session |

`lost-sharing` shows why the first is wrong for memory too: when the first session is cleared and asks again, there are two copies, and only one is charged.

**Tested by hand, not in CI.** Eight faults were put into copies of `Pool`, and Agda refused the proofs each time: a fork that forgets the second charge, a number with the whole budget as its limit, a cold fork that keeps the places, one slot too many, a name given twice, a released session that stays, another session than the one that was named, and other sessions lost when room is made.

## 5. Compiled

**8,540 histories with 204,960 commands agree, with both rules,** with an account in Python that lists the assignments and keeps a set of places for each session. Compared are everything that is told, the places held after each command, and the distinct places in memory at the end. A fork that isn't charged passes the budget in 968 histories.

**How memory was counted.** As in CA28Q: a second driver copies the last pool into one of GHC's compact regions and counts the distinct objects by their addresses. This is one GHC with Agda's own flags.

**256 keys, 16 paths of which 12 win, 32 sessions.** Each session asks for the same number, which needs 256 places. The size is that of the last pool, with the request, the paths and the rest:

| History | Budget, rule | Paths looked at | Charged at the end | In memory | Size, kB | Time, ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Cold forks, two rounds | 0 | 422,016 | 0 | 0 | 913 | 357 |
| | 2,048, nobody | 369,264 | 2,048 | 2,048 | 1,099 | 312 |
| | 2,048, the oldest | 422,016 | 2,048 | 2,048 | 1,101 | 360 |
| | 8,192 | 211,008 | 8,192 | 8,192 | 1,658 | 186 |
| One round, then four sessions | 2,048, nobody | 422,016 | 2,048 | 2,048 | 1,099 | 318 |
| | 2,048, the oldest | 211,008 | 2,048 | 2,048 | 1,101 | 164 |
| One number, then forks, two rounds | 2,048, nobody | 323,106 | 2,048 | 256 | 938 | 270 |
| | 2,048, the oldest | 422,016 | 2,048 | 2,048 | 1,101 | 334 |
| | 8,192 | 6,594 | 8,192 | 256 | 936 | 15 |
| 32 times: a fork, two numbers, release | 0 | 422,016 | 0 | 0 | 909 | 345 |
| | 256 | 211,008 | 0 | 0 | 909 | 192 |

**Giving up a shared place frees budget and not always memory.** With one number first and the oldest giving up, the shared copy is lost step by step. Each session then makes its own, and 256 places in memory become 2,048.

**A budget for one session is enough for 32, one after the other,** if each is released before the next one asks. A larger budget doesn't help there.

**Times** are medians of seven rounds after a warm-up, interleaved, with a new process for each history. The time is that of the whole process, and starting and stopping alone take 0.54 ms. A second shape, 64 keys with 256 paths, shows the same order in every row. Selections from the start took 8,339 ms for the first history, but each of them makes its own search, so this isn't the price of having no places. That price is the row with budget 0.

No run was stopped or skipped. The largest live data are 1.84 MB. All loads and ranges are in [`times.txt`](../../agda/ca29i/times.txt), the counts in [`recorded.txt`](../../agda/ca29i/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca29i/raw.csv).

## 6. What the budget doesn't count

- **The request, its first list of successful paths, and the lengths of paths.** With 256 keys they and the empty sessions take 913 kB, and 8,192 places take 745 kB more. Forks share the request and the list, but each opened session has its own. So the slots are the only limit on them.
- **Pools that a caller keeps.** The bound is for the current one. An old pool that is still used keeps its places in memory.
- **Unevaluated work.** The bound is about the values. The compiled program may hold more for a time.
- **Sharing.** The charge is at least what is in memory in all cases that were counted, and up to 32 times as much in the loads above.

## 7. Limits

- Only whole sessions give up places when a rule is asked. A part can be cleared by the caller.
- `oldest-first` goes by the last use of a session, and it doesn't see which places are shared.
- Each command looks through the list of sessions, so its cost grows with the slots.
- The search runs once when a session is opened, and it belongs to one fuel.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca29i/run.py record'`, then `measure 7 agda/ca29i/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca29i/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca29i/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base b19ded70933e805712f383c5b68402905aaaf960` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries, memory and times. **Trusted for section 5 only:** the reader of histories, Agda's compiler, GHC, its compact regions and the Python account.

No module of this step declares a primitive or binds a builtin. The two drivers have one postulate each, for input and output.

## 9. Recommendation

1. **Ask once before you fork, and give the budget room for all the forks.** Otherwise most of them begin cold, although their places are in memory.
2. **Let the oldest give up places if few sessions go on,** and nobody if all ask in turn.
3. **Release sessions as soon as they are done.** Then a small budget is enough.
4. **Charge shared places once only as a study of its own.** The third row in section 1 says what could be won. It needs an account of which copies are the same, and of who pays when the first one leaves.

No decision of Tim's is needed for this step to land.
