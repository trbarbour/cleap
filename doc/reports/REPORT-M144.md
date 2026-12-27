# Step M144: both reasons after two stops

Brief: `doc/TASK-LEAN-AFTER-1147.md`, M144 (PR 1201), the second proposal of step M135B. Measured on main 087b1f36. Code: `Cleap/Bridge/M144Stops.lean`. Tests: `Cleap/Tests/M144Tests.lean`. Trace: `doc/trace/M144.md`. Plan: `scripts/m144/PROTOCOL.md`.

## 1. Result

**A command can keep both reasons, and it costs nothing that can be measured.** When the fast way of `#logic_neg_find` has no answer and its table then stops at one of Lean's limits, only Lean's message is left today. `#m144_find`, a private version of the command, says this in place of it:

```
undecided: the query's table was asked, since the fast search reached one of its own limits (a divisor wasn't tried; the number of steps),
and it stopped at Lean's heartbeat limit (200000), while its reply was read.
cuts of the round, read but not checked by the kernel: budget cut at stage 2
Use `set_option maxHeartbeats <num>` to raise the limit that stopped the table.
```

| Rule of the plan | Outcome |
| --- | --- |
| A. A reply that `#logic_neg_find` completes has the same bytes | **Yes**, 209 of 209, at three heartbeat limits |
| B. After two stops there are the first reason, the limit, the stage and the remedy | **Yes**, 72 of 72. 71 also have the cuts of the table's round |
| C. No new "refused" or "no result" | **Yes** |
| D. The median difference is at most 100 ms for each kind | **Yes**, −122 to +12 ms. The single requests are in section 3 |

**No command changes here.** I propose this form for `#logic_neg_find`. That changes what a public command says, so it is Tim's decision.

## 2. How it works

- **The first failure is a value.** `after` gets it as an argument, so nothing that the table does can lose it. It holds the command's own reason, the stage (the request, the search, or the check) and every limit of the search that was in the way. The limits come from step M135's `barriers`, from the
  same run, and `look_search` says that this run is the command's search.
- **Only limits are caught:** Lean's heartbeats and recursion depth, and in the kernel depth, heartbeats and memory. They are recognised by constructor or tag, never by text. An interruption and any other error are thrown on.
- **The cuts are read before the answer.** Today's command reads the parts of the table's record in this order already. The version keeps the first parts when a later one stops. The kernel hasn't checked them, and the message says so.
- **The message is a pure function of the data**, so it needs none of the heartbeats that just ran out. It is still an error of Lean's kind (`Exception.isRuntime`), as today.
- **Heartbeats of the search are counted to the search.** Lean notices them only in the next stage, because the search is one pure computation (step M135B). The table's stages do the same: the stage named is the one after which the heartbeats were gone.
- **Two parts of the table's work are optional**, the proof that the inputs are defined and the search for a rule left out. The command goes on without them if a limit stops them, and so does this. If the heartbeats are gone, a later part stops, and the message names the optional one (found by Codex in the review).

## 3. The measurement

101 queries and 26 weeks of the scheduling client. 24 of the queries, from seed 1441, had not been run before.

| Heartbeat limit | Requests | Complete in both commands | Two stops |
| --- | ---: | ---: | ---: |
| 200,000 | 127 | 104 | 23: six queries of step M135B, 12 weeks, five held out |
| 20,000 | 77 | 57 | 20 |
| 10,000 | 77 | 48 | 29 |

The weeks have a search that may do no round, so that the table is always asked. In 68 of the 72 double stops the search had reached limits of its own. In the other four, all at 10,000, the fast way had used up its share: twice in the search, once while reading the request and once while checking.

**Time**, medians in ms. The requests of step M135B ran three times for each command, the others once.

| Kind | Requests | `#logic_neg_find` | `#m144_find` | Median of the paired differences |
| --- | ---: | ---: | ---: | ---: |
| `twos` | 15 | 112 | 114 | +1 |
| `strip` | 6 | 1,463 | 1,416 | +10 |
| `purse` | 12 | 3,077 | 3,123 | −1 |
| `thick` | 12 | 994 | 983 | +12 |
| `digits` | 24 | 505 | 492 | −3 |
| `crowd` | 4 | 374 | 377 | −2 |
| `circle` | 4 | 483 | 445 | −1 |
| held out, `thick` | 12 | 470 | 373 | −17 |
| held out, `digits` | 12 | 231 | 192 | +2 |
| weeks | 26 | 6,332 | 6,339 | −122 |

**Slower by more than 100 ms at the median of three:** `strip:10007` (+311 of 2,826), `purse:1` (+134 of 13,255), `purse:7` (+110 of 3,557), `purse:9` (+135 of 4,494), `thick:1` (+112), `thick:2` (+160), `thick:7` (+349) and `thick:8` (+1,366), the last four of about 22,000. In single runs: `held-thick:4`, `held-digits:11` and
nine weeks. 29 others are faster by as much, up to 7.3 seconds.

**These are the machine's scatter, not the version.** After the run, outside the plan, I counted the heartbeats of both replies for seven of these requests, twice each (`beats.sh`). They don't depend on the machine:

| | `strip:907` | `strip:10007` | `purse:1` | `purse:3` | `purse:5` | `purse:7` | `purse:9` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `#logic_neg_find`, thousands | 23,555 | 23,781 | 119,239 | 106,748 | 10,564 | 28,971 | 37,747 |
| `#m144_find` | 23,540 | 23,777 | 119,232 | 106,749 | 10,560 | 28,965 | 37,741 |
| Time difference, ms | −202 | +311 | +134 | −2,724 | −259 | +110 | +135 |

The `thick` requests stop at the same limit in both commands, so they do the same work too.

## 4. The awkward cases

All in `M144Tests`, by making the trouble at the start of each of the eleven stages:

| Trouble | What happens |
| --- | --- |
| An interruption | Thrown on, in each stage |
| An error that is no limit | Thrown on unchanged, in each stage |
| The heartbeats or the depth run out in the fast way | A reason to ask the table |
| The same in the table | Both reasons, with the cuts from the stage on in which they are known. If the depth runs out in one of the two optional parts, the reply comes without it, as today |
| The kernel rejects what the search found, and the table stops | Both are said |
| The kernel stops in both checks | Both are said, and none is called a refusal |
| Nothing of the limit is left when the message is made | The message is complete |

**Two things in today's commands came out of this.** Neither gives a wrong answer about a query.

1. **`#logic_neg_show` can call a stopped check a refusal.** If the kernel reaches a limit while it checks the table's reply, the message is "the kernel does not confirm the reply read by reduction: (kernel) deterministic timeout". It names the timeout, but begins with a refusal. `#logic_neg_find` gives the same message from its table.
2. **An interruption during that check becomes an ordinary error** in the same place (`NegShow.confirms`). The editor drops the result anyway.

Neither happened in the 870 measured commands. The version has both put right for itself.

## 5. What this doesn't show

- In all 72 double stops the table stopped at Lean's heartbeats. The recursion depth and the kernel's limits as the second stop are only tested, not met in a measured request.
- If the fast way has used up the whole limit and not only its share, the table stops in its first stage.
- An error in an optional part that is no limit is thrown on. Today's command drops it. No measured request had one.
- Whether the longer message helps users wasn't asked.
- A limit that is reached before the fast way begins, while the request itself is elaborated, still gives Lean's message alone.
- First unmet obligation: a proof that every request ends with a reply, both reasons, or an error that isn't a limit. The stages are tested one by one.

## 6. Running it again

`lake build Cleap.Tests.M144Tests Cleap.Bridge.LU1Client`, then `scripts/m144/run.sh DIR` on an idle machine (about an hour). `python3 scripts/m144/summary.py` prints `recorded.txt` again from `runs.tsv` and `texts.json`, which have every run and every message in full.

**The scripts need main 087b1f36** (commit 923da8a7 of this change): they use step M135B's `Probe.lean`, which reads a field that step LU4 has since replaced.

**After step LU4**, which changed how `#logic_neg_find` reads its request, `direct` and `after` follow the command again. With step M135B's program adapted for the occasion, each of the 281 pairs of request and limit ran once more with both commands, and with this one again after the last repair of the stages. Every reply has the same bytes as in `texts.json`: again 209 complete replies and 72 double stops. The times weren't measured again.

## 7. Checks

On main 973a0253 with step LU4, all exit 0: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py`, and `mypy --strict` for the two programs. `look_search` uses `propext` and `Quot.sound`. Left to CI: `scripts/test-checks.sh`.
