# Report: step M192 (the second change by the quick reader where it can read the query)

30 December 2026 · brief: `doc/TASK-LEAN-AFTER-1440.md`, M192 (PR 1508) · base: main 9af8c368, Lean 4.36.0 · theory: `Cleap/Bridge/M192First.lean` · search: `M192Seek.lean` · queries: `M192Client.lean` · tests: `Cleap/Tests/M192Tests.lean` · measurement: `scripts/m192` · trace: `doc/trace/M192.md`

**The question**: input x gets a number that the user chose. How does input y have to change then? Step M172's reader answers it for plain lists of guards, and step M183's also where sums have names. This step asks the first where it applies, and the second elsewhere.

**The answers are the same, and the gain is small.** All 2,056 answers are right, compared with trying every case without Lean. On the 18 large requests the choice of reader saves 11% of the time. On the others it costs 5 to 10 ms.

**Recommendation: if this ever goes into a command, use step M183's reader alone.** It is one reader less to keep, and no request gets more than 0.25 s slower by it. Neither reader is in a public command today, and this step changes none.

## 1. It can't matter which reader is asked

Both prove the same statement about the query itself, `Given.Means`. That statement leaves one answer:

| Theorem | What it says |
| --- | --- |
| `one_answer`, `Agree.eq` | Two right answers for one direction agree. If both are complete, they are equal. If one is a bound, the other isn't nearer |
| `readers_agree` | So the two readers agree on every query, from any evidence. It isn't about the search |
| `not_enough` | Where the first change is enough, no reader can say that a second one is needed |
| `first_ok` | The chosen reader's answer is right |
| `first_again`, `written_again` | It is also right for the request written again with the first change in it, and what `#logic_neg_find` finds there agrees |

**Another design** was to prove that both read the same rows. That would compare two programs, and it would break if one read a query in another order. The statement they prove is what matters to the user.

## 2. A query that isn't read, and a search that stops

These are two constructors of `Outcome`, so no text can mix them up:

| What happened | Reply |
| --- | --- |
| Not read: a choice | hi: how it has to change isn't read for a query with a choice. Nothing was searched |
| Not read: a case on an unknown | lid: how it has to change isn't read for this query, which isn't only guards and sums. Nothing was searched |
| The search stopped | with size = 4: lid: whether another number helps is undecided, since the fast search reached one of its own limits |

**A stopped search isn't tried again with the other reader**, since both give the search the same rows.

## 3. A name like an input's

```
let size : N := add size x        -- in `shadow`, below the input `size`
```

In a request `size` is still the input: a sum isn't something that the user can set. `shadow`, `clear` (the sum has another name) and `flat` (no name) have the same answers to all 30 questions. A sum's own name, `all` in `clear`, is refused as "isn't an input of this query".

## 4. The count

The questions and rules were committed before the run (`PROTOCOL.md`). They are step M183's 1,966, and 90 about the three queries above.

| | Questions |
| --- | ---: |
| Asked | 2,056 |
| By step M172's reader | 788 |
| By step M183's | 1,268 |
| Right without Lean, and as recorded by step M183 | 2,056 and 1,966 |
| Read by both readers, the same three answers | 788 of 788 |
| Written again, the same answer in the same words | 2,056 of 2,056 |
| Wrong | **0** |

**Can the judge fail?** It noticed all 4,816 answers that belong to another first number.

## 5. Time

One process with nothing beside it, five rounds in turn, medians in ms: middle and slowest.

| Requests | | This step | Step M172's reader | Step M183's reader |
| --- | ---: | --- | --- | --- |
| The large ones, plain | 18 | 776, 995 | 757, 969 | 840, 935 |
| Other plain ones | 30 | 62, 175 | 55, 159 | 56, 171 |
| Named sums | 50 | 91, 186 | not read | 81, 170 |

- **No request is more than 100 ms slower** than with either reader.
- **The large ones, against step M183's reader**: 14 are faster, six of them by more than 200 ms, and four are slower, by 60 ms at most. `summary.txt` has them one by one.
- **Asking which reader applies** costs 39 ms at most, on the large ones.
- **Step M183 reported a larger loss than there is.** It found 14 of these 18 more than 100 ms slower than step M172's reader; here it is seven. Lean remembers reductions, so a search that goes second is helped by the first. This step drops that memory before each search.

## 6. What isn't shown

- **First unmet obligation: a query with a choice.** Step M180's reader has the nearest change for one input there, but no first change that is fixed.
- A case on an unknown has no rows, for either reader.
- The times are for one query size: the 18 large requests are about six problems with the same guards.

## 7. How to check it

`lake build Cleap.Tests.M192Tests` computes the replies again and stops if one changes. For the count: `lake build Cleap.Bridge.M172Client Cleap.Bridge.M183Client Cleap.Bridge.M192Client`, then `lake build` in `scripts/m192`, and `python3 scripts/m192/run.py ask DIR` (20 minutes with two processes) and `time DIR` (7 minutes). `python3 scripts/m192/run.py tables scripts/m192/runs.jsonl scripts/m192/times.jsonl` judges the recorded answers and prints `summary.txt`.
