# Report M197: a found result is checked, also after an expensive search

Brief: `doc/TASK-LEAN-AFTER-1508.md`, M197 (PR 1570). Base: main 001d8780 (#1569). Rules fixed before the run: `scripts/m197/PROTOCOL.md`. Proofs and the private copy: `Cleap/Bridge/M197Found.lean`; tests: `Cleap/Tests/M197Tests.lean`; records: `scripts/m197/data`; all tables: `scripts/m197/summary.txt`.

## Result

`#logic_neg_find` searches the alternatives of a query one after another. When a search finds a result, the kernel checks it, with the heartbeats that the search has left of its part. A search can't be stopped, so an expensive one leaves nothing, and the result is dropped.

**With one other rule for this check, 34 more of 222 requests get an answer at a limit of 20,000, 50 more at 10,000 and 25 more at 5,000. No reply is lost or wrong at any limit, and at 50,000, 100,000 and the default 200,000 no reply changes.** The rule: the check may use all that is left of the fast way, and never less than an equal
part. The searches and the final check of "no result" have this rule already.

No command changes here. Whether `#logic_neg_find` should get the rule is a new question for Tim.

## 1. Step M193's section 5 again

On today's command, for step M193's 149 requests:

| limit | without an answer | a result was found and not checked | in step M193 | then with the new rule |
| ---: | ---: | ---: | ---: | ---: |
| 20,000 | 16 | **14** | 14 | 1 |
| 10,000 | 44 | **18** | 18 | 6 |
| 5,000 | 55 | **6** | 6 | 4 |

The others weren't read in time, or a search ended at a limit of its own (2). The private copy with the command's rule (`left`) has the command's text in all 1,332 runs.

## 2. Replies

| group | requests | 200,000 to 50,000 | 20,000 | 10,000 | 5,000 |
| --- | ---: | ---: | ---: | ---: | ---: |
| step M193's | 149 | 129, the same | 113 to 126 | 85 to 97 | 74 to 76 |
| `place`: the one with the result first, in the middle, last | 18 | 18, the same | 13 to 18 | 6 to 15 | 0 to 6 |
| `unread`: beside an alternative that isn't read | 14 | 14, the same | 10 to 14 | 4 to 12 | 0 to 6 |
| `two`: beside another expensive one | 20 | 18, the same | 9 to 18 | 0 to 15 | 1 to 7 |
| `both`: an unread one has a result too | 7 | 7, the same | 5 to 7 | 2 to 6 | 0 to 3 |
| `value`: one number is asked for | 7 | 6, the same | 5 to 6 | 3 to 5 | 1 to 3 |
| `table`: only an unread one has a result | 7 | 0 | 0 | 0 | 0 |
| **all** | **222** | **192, the same** | **155 to 189** | **100 to 150** | **76 to 101** |

`summary.txt` names every gain, and every reply with another text and the same verdict: the result now comes from an earlier alternative, or from the fast way where the table had it before.

**What is still open** where a result was found: 1 at 20,000, 6 at 10,000 and 7 at 5,000. Ten of these have eight alternatives, and the other four have four and the smallest limit. There an equal part is 156 to 625 thousand heartbeats, and the check needs up to 1,033.

## 3. The table

| limit | asked before | asked now | had an answer before | of these not needed now | the same answer now | lost |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 200,000, 100,000, 50,000 | 32 | 32 | 2 | 0 | 2 | 0 |
| 20,000 | 94 | 33 | 27 | 27 | 0 | 0 |
| 10,000 | 147 | 82 | 25 | 15 | 10 | 0 |
| 5,000 | 162 | 137 | 16 | 0 | 16 | 0 |

- A result that only the table has is kept: `held12_4_0` and `held12_8_2` from 50,000 up. `M197Tests` has a small one, `stuck`.
- **The group `table` doesn't test what it was made for.** Its results are the table's to find, but the table is undecided there or stops at its limit, with both rules. So the two requests above and the test are all that stands for this case.
- A loss is possible in principle: a check that fails now uses an equal part, and what comes later has less. In these runs 16 checks were stopped, two of them before a later alternative gave the answer, and after the other 14 the table was stopped too, as it was before.

## 4. The bound

| | nothing over its part | with what the searches were over |
| --- | --- | --- |
| at most one result is found | 2 x the fast way's limit (`one_found`) | plus that |
| any number of results is found | 3 x (`three_quarters`) | plus that |

- `run_within`: the fast way uses at most its limit, an equal part for each alternative, one more for each found result **after the first**, and all that anything was over. **This is reached** (`M197Tests`), so nothing smaller is true.
- So the new rule costs the table something only if a found result fails its check and another one is found. The fast way's limit is a quarter of the whole limit, and with nothing over a quarter of it always stays for the table.
- **Without the overshoot the bound is wrong**, with either rule: a search isn't stopped at its part. The largest overshoot was 10.9 million heartbeats, and at a limit of 20,000 the fast way used up to 4.6 times the whole limit. With both rules this is the same number.
- Every run was compared with the bound: at most 95% of it was used.
- `left_le_share`: no check may use less than with the command's rule.
- The kernel's own count of a check stayed below its limit in all runs (at most 911 of 50,000 thousand at the default limit, 300 of 1,250 at 5,000). The rule doesn't raise that limit.

## 5. Times

One Lean process, nothing else running, medians of three, with the sides in turn.

| requests | limit | command | copy, command's rule | copy, new rule |
| --- | ---: | ---: | ---: | ---: |
| the 64 with another reply, all together | 20,000 | 131.3 s | 132.0 s | **62.4 s** |
| of these, the 34 that gain an answer | 20,000 | 77.0 s | 78.8 s | **35.7 s** |
| 20 others by lot | 20,000 | 7.1 s | 6.9 s | 7.1 s |
| the same 20 | 200,000 | 7.3 s | 7.0 s | 7.2 s |

- 61 requests are more than 100 ms faster, since the table isn't asked. The slowest of the 64 takes 1.8 s, and 5.6 s before.
- **One is more than 100 ms slower**: `yes_4_0` at input 4, 963 to 1,083 ms. Its first alternative has a result after an expensive search. That was dropped, and the next alternative had an easy one. Now the first is checked, which is the larger check.

## 6. Interruptions and failures

`M197Tests` has each part interrupted, and with its heartbeats used up:

- An interruption reaches the user everywhere, with both rules.
- Heartbeats used up in the search of the alternative with the result: "stopped" with the command's rule, and the result with the new one.
- Heartbeats used up in the check itself: "stopped" with both.
- The joint check of "no result" is as step M193A left it.

## 7. Limits

- The requests are made up, by steps M186 and M193 and for this step, and not users' requests. The gains are at limits below the default. **Someone who never lowers `maxHeartbeats` sees no difference in these requests.** A search would have to use up all 50,000 of the fast way first.
- Only queries with choices are concerned. A query without them has one search and one check, and whether a result can be lost there in the same way wasn't looked at.
- Nothing new is trusted. The rule decides only whether the check is made, and the kernel checks the result on the query itself.
