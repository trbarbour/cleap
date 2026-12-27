# Report: step M138 (step LU2's experiment, repeated independently)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1033.md`, M138 · base: main 2d490bf5, Lean 4.36.0 · code and data: `scripts/m138/` (`PROTOCOL.md` was fixed before the runs), tests `Cleap/Tests/M138Tests.lean` · trace: `doc/trace/M138.md`

**All of step LU2's counts come out the same: 333 places, 299 requests, 200 answered by the search, 32 answers more than today, and all 78 weeks. No answer is wrong or lost. The times are a third to a half longer here than in LU2's record, for both commands alike, and the new one is again about four times as fast on the 299.**

**Two things are new.** The 32 are 25 different requests, since some are asked at several places. And `#logic_neg_find` still fails where a very large input stands beside one that isn't written as a number (section 5).

I wrote the search for the places, the reader of the replies, the clock and the tables anew. The reader takes the replies as data, not from the text of the messages. Where LU2 had a patched command, I asked `#logic_neg_find`, which is what came of it.

## 1. The places

| Count | |
| --- | ---: |
| Places in the files where a reply is asked for | 503 |
| of these with a request | 498 |
| different by file, text and `open … in`: **LU2's 333** | 333 |
| of these, Lean can ask: **LU2's 299** | 299 |
| Different requests: query, inputs, value, own answer, every rule | 221 |
| the same without the last two: **step M33's 216** | 216 |

- **The 34 left out:** 33 use a name of the theorem around them, and one is a test that has a wrong type on purpose. `places.tsv` has all 503 places with Lean's own message.
- **The five without a request** are other uses of the word: `.reply` in a macro, a projection or a pattern.

## 2. The answers

| | today's yes / no / open | new yes / no / open | by the search | open before, now answered |
| --- | --- | --- | ---: | --- |
| 464 places | 130 / 266 / 68 | 131 / 312 / 21 | 329 | 47 |
| **299 texts** | 99 / 155 / 45 | 100 / 186 / 13 | **200** | **32** (31 no, 1 yes) |
| 221 different requests | 76 / 109 / 36 | 77 / 133 / 11 | 147 | 25 (24 no, 1 yes) |

The 99 that go to the table have the reasons that step LU4 gives: 49 a value's equation, 36 the form of the query, 7 an answer of their own, 4 an undefined input, 3 every rule.

**Evidence.** Python worked out again all 462 direct answers of this study: that the numbers satisfy the guards, or that the derivation ends in a row that nothing satisfies. For the weeks a formula of my own agrees with every answer.

## 3. The times

Whole commands, one Lean process at a time, nothing else running. Each request has the median of three runs. Its sum over a set, in seconds:

| | today | new | the table with a quarter of the limit, then the search | LU2's record |
| --- | --- | --- | --- | --- |
| 26 weeks, hours times 1 | **26** answered, 85 s | **26**, 11 s | **26**, 83 s | 26, 26, 26; 65, 7 and 66 s |
| times 4 | **14**, 337 s | **26**, 11 s | **26**, 150 s | 14, 26, 26; 257, 7 and 112 s |
| times 60 | **18**, 319 s | **26**, 11 s | **26**, 182 s | 18, 26, 26; 244, 9 and 136 s |
| 299 texts | 254, 242 s | 286, 60 s | 286, 217 s | 254, 286, 286; 166, 42 and 152 s |

The longest new answer to a week took 0.6 s (a median of three), and today's longest 22.9 s.

**Compared with the record:**

- **The numbers of answers are the same**, also where today's command meets Lean's limit. That limit counts work and not time, so it doesn't depend on the computer.
- **My times are longer than the fifth that the protocol allows.** Today's command takes 1.3 times as long on the weeks at all three sizes, and 1.5 times on the 299. The new one takes 1.2 to 1.6 times as long. The order of the commands and the size of the gains are the same: 4.0 times
  as fast on the 299, against 3.9. I take the rest to be the computer. I can't prove it, since LU2 didn't record the work in heartbeats. `data/` has it now.
- **Slower by more than 100 ms:** LU2 names no request. Here there are three of 221: `round3H(5)` by 423 ms on 5.3 s, `sides` by 221 ms on 1.5 s, and `pinned`, 1, by 179 ms on 7.0 s. **I take all three to be chance.** The new command asks the table for each of them, and its heartbeats are the same to less than 1%.
  And today's command run a second time differs from itself by up to 832 ms, with 13 requests "slower" and 18 "faster" by more than 100 ms.
- **The third order** answers what the new command answers, and keeps most of the waiting. 16 requests are more than 100 ms slower with it, all with the same work to within a few percent but one (`between'`, 15% more). LU2 found three.

## 4. Requests that nobody had asked

| | today's yes / no / open / at a limit | new | by the search |
| --- | --- | --- | ---: |
| 76 with other coefficients (2 to 15), 24 of them with choices | 26 / 29 / 21 / 0 | 26 / 50 / 0 | 52 |
| 26 weeks times 7 | 1 / 0 / 0 / 25 | 18 / 8 / 0 | 26 |
| 20 random weeks | 7 / 2 / 0 / 11 | 7 / 13 / 0 | 20 |
| 5 weeks times 10^12 | 0 / 0 / 0 / 5 | 3 / 2 / 0 | 5 |
| 75 requests that later files ask | 28 / 10 / 31 / 6 | 29 / 28 / 18 | 47 |

The new command takes 0.4 s for a week in all these sizes, 0.5 s times 10^12, and today's most often meets its limit after 20 to 30 s. All answers in the first four rows are right, by trying all numbers or by the formula. The requests with choices aren't for the search. The table answers all 24 of them.

**Wrong evidence, and evidence for another request.** 234 direct answers were changed in up to nine ways each and put to other requests of the same query, and the weeks to one another: **4,070 verdicts of the kernel. All are what Python had worked out:** 3,540 refused, 530 accepted. A plan is accepted for another week that allows it. A "no" is never accepted for another week, even if that one has no plan by the same three guards, since the message shows the first week's numbers.

**Unknowns without a name.** All 802 rows in the messages were read back from the text, half of them written with `unknown 1`, `unknown 2` and so on. Each is a row of the query, with no term left out.

## 5. What isn't answered

- **Very large inputs beside others.** Step LU4's report says that a public input may have any size. That holds if *every* input is written as a number. With `spare` at 10^30 and `.succ .nzero`, or 10^30 inside a pair, `#logic_neg_find` fails at the recursion depth after 2 to 4 seconds, as `#logic_neg_show` does. Six requests in the tests of
  steps M115, M129 and M131 show it. The cause: `NegFind.direct` decides `Inp.Total` by counting as soon as one input isn't written as a number.
- **Where the search stops:** four of the later requests (`boxes` and `boxesBare`, at inputs such as 5 and 1) reach a limit of the search. The reply is "open", although `#logic_neg_confirm` proves "no result" for `boxes` at 5 and 1. So there are misses, only not among the 299.
- **Zero misses among the 200 say nothing about others.** These requests are examples and tests of this repository. No outside user's request is among them.
- **74 of the 221 different requests aren't for the search** and take the time of the table as before: 37 values whose equation isn't read, 27 of another form, and 10 for the other reasons of section 2.

## 6. What I propose

**Close the gap with large inputs** in `#logic_neg_find`: prove each written input total and count only the others. Step M115 has the proof for such a mixture, and step M137's `know` reads the request in that way. Until then the sentence in LU4's report needs that condition too. Otherwise I see no reason to change anything.

## 7. Checks and commands

```sh
cd scripts/m138 && lake build
python3 measure.py typed /tmp/m138 && python3 measure.py judge /tmp/m138      # 15 and 3 minutes, three processes
for r in 0 1 2; do python3 measure.py time /tmp/m138 $r; done                 # a little over two hours, one process
python3 summary.py typed data; python3 summary.py judge data; python3 summary.py time data
```

- `data/` has every record, compressed, and `summary.txt` the tables. `mypy --strict` on the scripts.
- **Axioms:** nothing is proved here. The tests use the library's theorems, which depend on `propext` and `Quot.sound`.
- **Not repeated:** LU2's patched command itself, its microseconds for each stage, and the comparison of old and new messages.
- **Changes after the protocol was fixed** are listed at its end: my reader first counted large inputs, and the random weeks were timed once, not three times. The timing took seven minutes more than its two hours.
