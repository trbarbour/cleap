# Report: step LU4 (`#logic_neg_find`)

27 December 2026 · source: `doc/reports/REPORT-LU2.md`, section 4 (Tim chose the new command on 27 December), and "Conditions for offering it" in the review after #1033 (PR 1147) · base: main 83333848, Lean 4.36.0 · code: `Cleap/Bridge/NegFind.lean`, tests `Cleap/Tests/NegFindTests.lean` · data: `scripts/lu4/` · trace: `doc/trace/LU4.md`

**`#logic_neg_find` is a new command. It answered all 78 weeks of the scheduling client, each in at most 0.41 seconds. Of 299 earlier requests it loses no answer, has 32 more, and none is slower by more than 100 ms. `#logic_neg_show` says what it said before.**

```
#logic_neg_find ask ⟨2, 5, 5, 2, 2, 0, 0, 2, 1, 2, 2, 1, 0⟩

no result at this input, since these can't hold together:
  guard 10: aThu ≤ 0
  guard 11: bThu ≤ 1
  guard 12: 2 ≤ aThu + bThu
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
```

## 1. The five conditions

| Condition | How it is met |
| --- | --- |
| Name the claim | Each direct answer says that it was found "not with the table". The command declares nothing and gives no certificate. Requests with choices, for all rules, with an answer of their own or with an undefined input go to the table, exactly by step M39's test (`outside_none`). |
| Check the original terms | The kernel checks `Shown` or `Excluded`, statements on the query's own term and input. **They contain what is shown**: the result, the private numbers, the guards as rows and the requested value. Changed ones are refused in the tests, and so is evidence against one value for "no result". |
| Account for the entire request | The search has step M92's limits (1,000 divisors, 60 facts and so on) with 1,024 bits for the tables. Reading and checking have a quarter of Lean's heartbeat limit. The table keeps the rest, and its kernel check has a count of its own. |
| Keep causes separate | The reply is a type: a checked answer, or a cause with the table's own reply and cuts. A search that stops, a limit of Lean's, a kernel check that stops and one that refuses are four different causes. Any other error fails the command. An interruption is thrown on. |
| Show the relevant conflict | The guards that conflict are written out, as above. The guide and the tutorial have the command. |

Outside the kernel are the names of the unknowns and the words around the numbers, as in `#logic_neg_show`.

## 2. Times of the two commands

Whole commands, in milliseconds. The weeks ran once at each size, the earlier requests three times.

| | Command | yes | no | open | at Lean's limit | median | 95% | most | sum |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 26 weeks, hours × 1 | show | 18 | 8 | 0 | 0 | 1,633 | 4,563 | 4,824 | 63.5 s |
| | **find** | 18 | 8 | 0 | 0 | 302 | 344 | 353 | 7.6 s |
| × 4 | show | 13 | 1 | 0 | **12** | 5,461 | 16,134 | 16,317 | 258.9 s |
| | **find** | 18 | 8 | 0 | 0 | 310 | 323 | 359 | 7.6 s |
| × 60 | show | 18 | 0 | 0 | **8** | 7,064 | 16,364 | 16,564 | 245.9 s |
| | **find** | 18 | 8 | 0 | 0 | 308 | 349 | 406 | 7.6 s |
| 299 earlier requests | show | 99 | 155 | 45 | 0 | 135 | 3,069 | 16,809 | 168.7 s |
| | **find** | 100 | 186 | 13 | 0 | 52 | 465 | 5,478 | 42.5 s |

The weeks agree with step LU1's enumeration. 34 more places in the files aren't closed terms, so neither command can be asked there.

Of the 299, **200 were answered directly** and 99 went to the table: 49 ask for a value whose equation the search doesn't read (section 4), 36 aren't a plain list of guards, 7 bring an answer, 4 have an undefined input and 3 ask for every rule. No eligible request of this set made the search stop. The tests make it stop by taking its limits away one at a time.

## 3. Hard requests

| Request | show | find |
| --- | --- | --- |
| `2c·a = 2c·b + c`, c up to 10^30 (step M39 measured 105 s for step M30's finder at c = 100,000) | no, 0.46 s | no, 0.09 s |
| `(2c+1)·a = 2c·b + c` with `a < c`, c from 1,000 to 10^30 | open, 0.48 s | no, 0.09 s |
| a public input of 10^30 that no guard reads | yes, 0.05 s | yes, 0.03 s |
| a public input of 3,000 that a guard reads | yes, 0.66 s | yes, 0.04 s |
| **the same with 10,000, or 10^30** | **fails at the recursion depth** | yes, 0.04 s |
| a requested value of 3,000 | no, 1.2 s | no, 0.5 s |
| a requested value of 10,000 | fails | fails |

**Where the search is asked, a public input may now have any size.** A query with choices goes to the table, which still fails at 10^30 where a guard reads the number. My first version counted an input's successors like `#logic_neg_show`, and took 1.6 s to give up on the unused 10^30. The command now takes a number as it is written, with a proof that it is the request's (`Reading`, on the lemmas of steps M74 and M91).

**Corrected on 27 December, evening.** As it landed, this held only if *every* input was written as a number. With 10^30 beside `.succ .nzero`, or in a pair, the command failed at the recursion depth, since it then counted all inputs. Step M138 found it. Now each input is read by itself, by step M115's parts: a number, a successor of one, or something that is counted. The same goes for the test whether the inputs are defined, also when the table is asked. The tests have six such requests. All 431 requests above, asked again of the old and the new command, get the same replies word for word. None is 100 ms slower. The weeks take 5 to 7% longer, about 20 ms each.

The last row isn't the command's: writing `Request.value … (.ofNat 10000)` already fails, since Lean proves there that the value is total by counting it.

## 4. What this doesn't show, and what could follow

- The 299 places and the weeks were chosen by us. None comes from an outside user.
- **49 requests for a value still go to the table.** Step M9 reads the equation of a value only where it is a difference, so "is 9 a result?" isn't searched where the result is `a + b`. Step M56 has rows without that restriction. This is the largest gain that I see.
- A fast way that fails after using its whole quarter leaves the table three quarters. A table answer that needs more than that would be lost. None did here.
- The kernel's check of what was found can take up to a quarter of the limit in addition, since the kernel keeps a count of its own.

## 5. Reproduce

```sh
lake build Cleap.Tests.NegFindTests Cleap.Bridge.E5Fixtures.Find Cleap.Bridge.LU1Client
cd scripts/lu4 && lake build && python3 measure.py run /tmp/lu4 && python3 measure.py tables /tmp/lu4
```

The run takes about 9 minutes on two cores. `runs.tsv` has every run, and `summary.txt` is made from it.
