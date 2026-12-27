# Report: step LU3 (a desk for three people over four days)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1033.md`, LU3 · base: main 2d490bf5, Lean 4.36.0 · client: `Cleap/Bridge/LU3Client.lean` · tests: `LU3Tests.lean` · protocol, questions and every run: `scripts/lu3` · trace: `doc/trace/LU3.md`

**`#logic_neg_find` got all 20 desks right, the five changes that were kept back included, in at most 1.4 seconds each. `#logic_neg_show` stopped at Lean's limit on 13 of them, after 6 to 15 seconds.**

- **What a "no" says.** Where one day is short, the reply names the four constraints of that day. Where the budget is too small it names seven, and doesn't say by how much.
- **What still fails.** "Can Ada have 7 hours in all?" has no answer from either command, since the result is a sum.
- **What a user repeats.** A question about another expression needs the whole problem written again. A least and a most for each number avoids that for fixed assignments, single values and "another plan".
- **A mistake that is still accepted.** A choice after guards without brackets gives a plan that breaks the guards.

These are my own trials, not a user's. No command, default or guide is changed.

## 1. The problem

Ada, Ben and Cyn cover 6, 4, 7 and 5 hours from Monday to Thursday. Each is free for some hours a day and works at most so many in all. Ada's hour costs 3 and the others' 2, the budget is 52, and Ben's Wednesday is fixed at 3 hours. That is 32 numbers given, 12 to find and 32 constraints. The budget makes this another kind of problem than the week of step LU1.

The protocol was committed first, then the client, then the five changes were asked. `check.py` finds out without Lean whether a desk has a plan: it combines the days' possible totals. I compared it with a plain enumeration on 400 small random desks (67 with a plan), and they agreed.

## 2. The answers

| Change | Plan? | find | show |
| --- | --- | --- | --- |
| none | yes | yes | yes |
| Cyn away on Tuesday | no | no, 4 constraints | limit |
| Wednesday needs 10 | no | no, 7 constraints | limit |
| budget 49 | no | no, 7 constraints | limit |
| Ada at least 2 on Thursday | yes | yes | yes |
| *kept back:* Ben away on Thursday | no | no, 4 constraints | limit |
| Monday needs 9 | no | no, 7 constraints | limit |
| budget 50 | yes | yes | limit |
| Cyn away on Monday | yes | yes | yes |
| Ben 2 on Wednesday, Cyn at most 6 in all | yes | yes | yes, and limit at four times the hours |

With all hours and the budget times four the rest is the same. "Limit" is Lean's recursion depth.

| Times in ms, one run each | find: median, most | show: median, most |
| --- | --- | --- |
| 10 desks | 914, 1,299 | 11,713, 14,972 |
| the same, times 4 | 932, 1,346 | 14,044, 14,649 |
| 3 values for Ada's Monday | 939, 966 | 4,595, 7,620 |

**Each answer was checked again.** All 35 plans that were shown for the desk satisfy every constraint, the requested value included, and a plan "besides" the first differs from it. For all 46 replies with named constraints, those alone have no solution. With wrong numbers put into the recorded replies, `check.py` reports them.

**No loss above 100 ms.** One request looked slower by 163 ms with `find` (the first of its file). Run five times, the medians are 332 and 325 ms.

## 3. Values, and another plan

- **Ada's Monday**: 0 hours is excluded, since Ben has 3, Cyn 2 and 6 are needed. 2 and 4 are possible. All three are right.
- **Ada's hours in all**: 7 is possible and 9 isn't, since 22 hours would then cost 53. **Neither command says either.** This needs a query of its own with a sum as its result. Both stop at the recursion depth, and the message advises a higher one. With 100,000 the reply comes after 16 seconds: "undecided: the result is not read". So the advice costs time and doesn't help. The search reads a value's equation only for a result that is one unknown or a difference, as `REPORT-LU4.md` section 4 found on 49 other requests.
- **Another plan, by choices in the query** as in step LU1: 24 choices and the whole problem again. It took 16 s where there is another plan. Where there is only one it stopped at the limit, and with higher limits it ran out of memory at 14 GB.
- **Another plan, by moving a bound**: another plan has an hour less or more in one place, so it is a plan of one of 24 desks that differ from the first in one bound. `another` in the tests proves this. All 46 requests were right, 0.6 to 1.2 s each. To learn that there is **no** other plan a user must ask all of them, about 16 s together, since a command takes one request.

## 4. The table and the direct answer

| | `#logic_neg_show` | `#logic_neg_find` |
| --- | --- | --- |
| A "no" | a tree of cases, with guards by number | the constraints that conflict, written out with today's numbers |
| A plan | the same names and numbers, and how it was generated | names and numbers, and that the kernel checked them |
| The rule for clashing guards left out of the table | "unanswered", with the first guard that it can't treat | the same right "no" as with the rule |
| A query with choices | the table's answer | the table's answer, and says so |

So `find` doesn't need well-chosen rules here. A table is still required, although nothing of it is used.

**Is the explanation enough to act on?** For a single day, yes: "aThu ≤ 2, bThu ≤ 0, cThu ≤ 2, 5 ≤ aThu + bThu + cThu". For the budget, only partly. "Wednesday needs 10", "Monday needs 9" and "budget 49" all name the same seven constraints. The first two are 7 short and the last is 1 short, and the reply doesn't show it. The search has the multipliers that prove the conflict, so the reply could add: "3 times the needs, less Ben's and Cyn's hours: at least 59 is needed, and 52 is allowed".

## 5. What a user writes beyond the problem

| What | How much |
| --- | --- |
| The 32 inputs | named in the query, again in `#logic_graph`, and again to pass a desk to the query |
| Rules, a run, an artificial result, a wrapped request | a line each |
| `noncomputable`, and `.ofNat h` with its proof for a variable `h` | found only from Lean's errors |
| **The whole problem again** | for Ada's hours in all; for another plan by choices; for a second table, since a query may have one |
| `maxHeartbeats` raised five times | for `#logic_graph` in the first two of these |

**The inputs can be passed by name**, `desk.input (needMon := 6) …`. A wrong name is refused and the order doesn't matter. No guide says so, and by position two swapped numbers go unnoticed. The client uses names now.

**A least and a most for each unknown is worth copying.** It cost 24 constraints. With it, a fixed assignment, a day off, a question about one value and "another plan" are each a change of one or two numbers. A least total for each person would have covered "exactly 7 hours in all" as well. I saw that only afterwards.

## 6. A warning and a preset, in prose

**The mistake.** Thursday alone needs 5 hours, and Ada and Ben have 2 each. With brackets, `g &> (x <|> y)`, both commands say no. Without them the answer is "3, with a = 2 and b = 3", although Ben has only 2. That is right for what was written, since `g &> x <|> y` means `(g &> x) <|> y`.

> **Warning**, at `<|>`: The guards before this choice hold for its first alternative only: `a ≤ ma`, `b ≤ mb`, `need ≤ a + b`, `1 ≤ a`. If they are meant for every alternative, write `… &> (x <|> y)`. If not, write `(… &> x) <|> y`, and this warning goes away.

It has to look at the text of the definition, since the brackets are gone afterwards. Any brackets that the user writes silence it, so a query that means this isn't blocked.

> **Preset**: `#logic_neg_table desk standard` stands for `rules [guardAtom, letFree, valueClash, guardsClash, alternatives, freeN]` and the usual run. The command prints the list that it stands for, so that nothing is hidden, and a user can start from it.

I haven't tried this one list on all queries. Step LU1 found that the order matters. With `#logic_neg_find` the rules matter less than they did, so I would do the warning first.

## 7. What I would do next

1. **Read the equation of a value that is a sum** in `#logic_neg_find` (rows of step M56). It answers "7 hours in all", and is the largest gap in both clients.
2. **Say by how much a sum of constraints fails**, as in section 4.
3. The warning about brackets. This is a change that Tim decides.

## 8. Reproduce

```sh
lake build Cleap.Bridge.LU3Tests
cd scripts/lu3 && lake build && python3 check.py run /tmp/lu3 && python3 check.py tables /tmp/lu3
```

About 6 minutes on two cores. `scripts/lu3/runs.jsonl` has every run with its full reply, and `python3 check.py tables .` checks it again. In its tables "WRONG" stands beside the two replies to the query without brackets, measured by what was meant.

**Trusted:** for the plans and conflicts of `find`, Lean's kernel. For the times and the count, also the compiler and the script. **Axioms:** `propext` and `Quot.sound` at most, pinned in `LU3Tests`.
