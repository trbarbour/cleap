# Step M143A: totals, both reasons and earlier names in the two question commands

Source: `doc/DECISION-M143-M146.md`, which Tim approved on 28 December 2026. Briefs M152, M153 and M156 of `doc/TASK-LEAN-AFTER-1201.md`. Trace: `doc/trace/M143A.md`. Plan, committed before the runs: `scripts/m143a/PROTOCOL.md`.

## 1. Result

**`#logic_neg_find` now answers "can the total be 7?"** Of 941 earlier requests it settles 864 in place of 783. No answer is lost or changed, and all 119 requests with an independently known answer are right, where 45 were before.

**When the table stops too, both reasons are shown**, in all 7 such requests. **`#logic_neg_show` replies to `digits:9`**, which used to fail after its reply was already checked. **A kernel check that stopped is called undecided** in both commands, and no longer a refusal.

**It costs nothing on requests that were answered before.** The 227 requests that changed or are slow took 181 seconds and take 105. Two medians are more than 100 ms higher with more work: Ada's 7 and 9 hours times 10⁹, 499 to 1,060 and 508 to 726 ms. Both failed before and are answered now.

**Left out: 1,024 bits for every number.** It can lose settled answers of made-up requests, as step M155 found, and Tim decides about it.

## 2. What changed

**`#logic_neg_find`**

- **A value of a sum** (step M143). A requested value of a result such as `a + b + c` is read as rows, and the search answers it: a plan with that total, or the guards that exclude it. The result is first written as one plain sum, by a function that is proved to keep the query's meaning. What the kernel checks is still about the original query and input. Choices, undefined inputs, supplied
  answers, requests for every rule, and "any result" of a longer sum take the old way.
- **Both reasons** (step M144). If the table is asked and stops at a limit, the message says why the search had no answer, where the table stopped and at which limit, which cuts it had read, and which option raises that limit. It says that the matter is undecided. Before, only Lean's text about the limit was left.
- **The length of numbers stays as it was: 1,024 bits in a table, 128 in the rounds, 256 in the last sum.** Tim approved 1,024 for all three (step M145), on evidence without a loss. Then step M155 found made-up requests that lose their answer with it. The decision asks that every settled answer is kept, so this part waits for Tim, who has been asked with step M155's numbers.

**`#logic_neg_show`**

- **The names are read before the record** (step M146), after the answer is settled.

**Both commands**

- **A kernel check that stopped is no refusal** (brief M153). `NegShow.confirms` keeps the kernel's own answer. A refusal has the old text. A stop says "undecided", with the limit and its option. An interruption ends the command, where it used to become an ordinary error.

The engine of step LU4 is kept in `NegFindParts.lean`, because the studies M143 to M145 and this comparison need it.

## 3. What is said (brief M152)

941 requests, each asked by the command as it was, with each change alone, and with all of them. `before` was first compared with what was recorded before any change: 940 requests, and no text differs.

| Side | Yes or no | Open | Stopped by Lean's limit | Lost or changed answers | Known answers right, of 119 |
| --- | --: | --: | --: | --: | --: |
| `before` | 783 | 102 | 22, with Lean's text | | 45 |
| totals alone | 864 | 36 | 7, with Lean's text | 0 | 119 |
| both reasons alone | 783 | 102 | 22, with both reasons | 0 | 45 |
| longer limits alone | 785 | 101 | 21, with Lean's text | 0 | 45 |
| all of them | 866 | 35 | 6, with both reasons | 0 | 119 |
| **`now`**, without the longer limits | **864** | **36** | **7, with both reasons** | **0** | **119** |

The other 34 are requests that aren't closed terms and have the same error on all sides.

- **The changes don't disturb each other.** Each reply of the combined command is that of one change alone. The only exception is the text of `thick:7`: its first reason names one search limit fewer when longer sums are allowed.
- **81 requests more have an answer**, all of them values of sums: 66 were open, and 15 had stopped at Lean's limit, among them all of Ada's totals.
- **128 answers that the table gave come directly now.** The answer is the same. The words are the search's: the numbers of a plan, or the guards that exclude the value, in place of the table's rule. A plan can have other numbers, and there are no cuts to report, since the table isn't asked.
- The requests of the brief's matrix are among these: Ada's totals, queries with several kinds of sums (`mixed`), a choice (`either`, unchanged), and a value with supplied evidence (`M19Tests`, `pinned`, unchanged).

## 4. What it costs

One process at a time on an idle machine, five rounds, the first side changing from round to round. `again` is the old command a second time.

| Requests | Old | Old again | New |
| --- | --: | --: | --: |
| 227 that changed, were slower in the sweep, or take a second or more | 180.7 s | 181.1 s | 105.1 s |
| 11 hard ones: all that stop twice, and `digits` 9, 14, 17, `thick:9` | 164.0 s | 163.4 s | 163.7 s |

The numbers are sums of medians. The first row was measured with the longer limits still in. On its sums and clients they make no difference: the replies are the same and the heartbeats differ by at most 6 of the 200,000 allowed. The second row is the command as it is now.

**Every median that is more than 100 ms higher:**

| Request | Old | New | Why |
| --- | --: | --: | --- |
| Ada, 7 hours times 10⁹ | 499 ms, no answer | 1,060 ms, a plan | **more work**: the old command stopped early at the recursion limit |
| Ada, 9 hours times 10⁹ | 508 ms, no answer | 726 ms, excluded | **more work**, for the same reason |
| `digits:9` | 24,821 ms | 24,981 ms | the same heartbeats |
| `thick:119` of the second seed | 17,094 ms | 17,201 ms | the same work. The old command measured again is 131 ms higher |

For `digits:9`, `again` isn't slower. Other hard requests differ as much between two runs of the old command (`thick:8` by 302 ms), so I take it for noise.

**Two stops cost nothing** (step M144): five of the seven medians are lower than before.

**`digits:17` needs no exception** in this version: 176 before, 183 again and 180 ms now. In the single sweep the longer limits took it from 170 to 243 ms.

## 5. Names in real files (brief M156)

Six requests for `#logic_neg_show`, on the file's own thread: each in a file of its own, all in one file, and all in the other order. Five rounds.

| | Names last | Names first |
| --- | --- | --- |
| `digits:0`, `strip:5`, `purse:0`, `circle:0`, `digits:14` | a reply, in each place | the same bytes |
| `digits:9`, alone, as the sixth and as the first | stops, 15 times of 15 | a reply, 15 times of 15 |

- **The first operation that fails is the reading of the names**, each time: Lean notices there that the kernel's check has used up the limit.
- **Commands before it make no difference here.** The thread had used from 25,629 to 357,510 heartbeats, in the unit of Lean's option, when `digits:9` began, and it ended in the same way. The kernel counts by the thread, so other files may differ, in both orders.
- **Time.** The heartbeats agree within 1. Three medians of `digits:9` are higher, by 257, 266 and 306 ms of 22.7 to 22.9 seconds, and one of `digits:14` by 131 ms of 15.6 seconds. For `digits:14` the other two are higher by 7 and 67. In each round the files with the names first ran before the others.
  So I asked `digits:9` again, eight times with both orders in turn: 23,740 and 23,833 ms, 93 ms apart. The order of the files was most of it.
- A name that can't be read, and that together with a refused reply: `Cleap/Tests/M146Names.lean`.

## 6. A check that stopped (brief M153)

| What happens | Test |
| --- | --- |
| The classification is a pure function of the kernel's constructor. A refusal is exactly what is neither an interruption nor one of three limits | an `example` for every constructor, `M143ATests` |
| Real refusal, heartbeat limit, depth limit, interruption | `NegShow.confirms` on a right, a wrong and a long proof |
| Memory limit | **made up**: the kernel's exception is constructed, since a real one could take the machine's memory |
| Each stage of the search with an interruption, used-up heartbeats, the depth limit and an ordinary error | `M143ATests`, a total |
| The same for the table's stages, the optional ones included | `M144Tests` |
| An interruption in an optional part of `#logic_neg_show` | `M143ATests` |

**Optional parts.** Both commands can do without a proof that the inputs are defined and without a rule left out. When such a part has an ordinary error, both go on without it, as before. Step M144's trial showed that error instead. That is another question, so it isn't part of this change. No request met such an error.

**The environment** isn't changed: the kernel's result is dropped, as before.

## 7. What moves

- **An unreadable name is reported earlier.** If both the names and the reply are bad, the error about the names may now come first (`Cleap/Tests/M146Names.lean`).
- **A reply can come after its budget.** The kernel counts by itself, and Lean looks at its limit only between parts. With the names read before, nothing looks after the check, so a reply that is checked is shown, also when the check went beyond the limit. `digits:9` uses 216,558 heartbeats of the 200,000 that are allowed. This removes a late look at the limit and saves no work.

## 8. What this doesn't show

- **The plan was changed twice during the runs.** The longer limits left the change, so `now` had a sweep of its own. And the plan wanted quiet runs of every request above a second. Only the first 16 of the 77 hard ones were done in that way before I cut it to those that stop twice and the brief's matrix. The others have one run each in the sweep, beside two other processes, with the same heartbeats on both sides.
- The old command stands here on the new check by the kernel, so its messages for a stopped check are new too. None of the 940 recorded texts has such a message.
- The requests are the project's own and made-up ones. No user wrote them.
- "Any result" of a sum of three or more numbers still goes to the table (step M154 studies it), and so does a query that names a sum before its guards.
- First unmet obligation: a real memory limit of the kernel hasn't been met.

## 9. Running it again

`lake build`, then `scripts/m143a/run.sh DIR` on an idle machine, about five hours. `python3 scripts/m143a/summary.py tables` prints `recorded.txt` again from `runs.jsonl.xz`, which has every run. There `four` is all changes with the longer limits.
