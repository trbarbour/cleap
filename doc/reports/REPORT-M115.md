# Report: step M115 (a proof for the inputs that are written as numbers, a test for the rest)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-928.md`, M115 (PR 976) · base: e65d299e (PR 960, which has M103), Lean 4.36.0 · module: `Cleap/Bridge/M115Parts.lean` · tests: `Cleap/Tests/M115Tests.lean` · trace: `doc/trace/M115.md` · the rules were written down before the measurements, in `scripts/m115/PROTOCOL.md`

**Yes, the proof for written numbers can be mixed with the test, input by input.** With an unused input of 10^30 beside one that isn't written as a number, `#logic_neg_show` would answer in 0.14 s. Today it gives up after 2 s.

**None of the project's 216 client requests gains from it.** In 188 all inputs are numbers, 25 have no input, and in 2 the only input is an unknown. One mixes the two: the pair `(⊥, 7)`, in a test, and its number is small. `q.input 2 (10 ^ 30)`, the usual way to write inputs, always writes numbers. So I advise against adopting it now.

A study: no table and no command changes.

## 1. What is proved

Since step M103 a proof replaces the test for total inputs if **every** input is written as a number. One other input, such as `.succ (.succ .nzero)`, brings the test back for all.

- **`Parts ρ`** says for each part of an input how it is dealt with: proved, because it is written as a number, or tested. The type names the value of each part. So parts for another input, or with one part missing, are refused by the kernel.
- **`Parts.test`** tests only what isn't proved. **It holds exactly if all inputs are total** (`test_iff`). So an unknown can't be hidden among numbers, whatever parts are given.
- **`mixed_eq`:** the reply with the smaller test is the reply, for every input, also one that isn't total. The kernel confirms the message for the user's own answer through this equation, as in M103.
- **`mixed_settled`:** M103's proof is the case in which nothing is left to test.

This also works inside pairs: `(3, ⊥)` has a proved part and a tested one.

An ordinary program finds the parts (`parts`). It unfolds the client's definitions, but not the number, and looks through at most 20 successors, because a longer look would be a count. Where it finds no number, the command's own test stays.

## 2. Test cases

`lo ≤ a ≤ b`, the result `a + b`, and an input `z` that no guard reads. Milliseconds, the median of three, for any result; the requests for one value are alike (`summary.txt`).

| `lo` | `z` | today | mixed |
| --- | --- | ---: | ---: |
| `succ (succ 0)` | 3 | 136 | 140 |
| `succ (succ 0)` | 300 | 202 | 144 |
| `succ (succ 0)` | 3,000 | 788 | 141 |
| `succ (succ 0)` | 30,000 | gives up | 227 |
| `succ (succ 0)` | 10^30 | gives up | 145 |
| 2 | `succ` 10^30 | gives up | 150 |
| 300 successors | 10^30 | gives up | 298 |
| an unknown | 10^30 | gives up | 48 |
| 2 | 3,000 successors | 776 | 773 |
| 2 | 10^30 | 138 | 139 |

- **Messages:** the same wherever the command answers today.
- **An unknown beside 10^30** is now reported ("no valuation of the domain has this input"), where the command gives up today.
- **No gain** where the large number itself is written as successors: it is tested.
- **A number that a guard reads is still counted** by the search, as in M103. With 10^30 there, both ways give up.

## 3. The 216 client requests

I also tried the mixed way in place of M103's for every request, since one way would be simpler than two. Two rounds of all, and eight more of the 20 that looked slower.

| | Today | Mixed |
| --- | ---: | ---: |
| all requests | 175.0 s | 172.8 s |
| at the median | 211 ms | 212 ms |
| Lean's heartbeats, all | 1,118.0 million | 1,119.2 million |

- **Messages:** the same in all 592 pairs.
- **Two requests are more than 100 ms slower after ten runs:** `pinnedBy(1) 1`, 8.9 s instead of 8.2, and `under(100, 200) 49`, 2.9 s instead of 2.75. Their heartbeats grow by 0.03% and 0.06%.
- **Six requests** have a pair as input, and M103 doesn't see the numbers in it. The mixed way does, but they are small, so nothing is gained.

## 4. If it is wanted later

**Use it only where M103's proof isn't found**, one more line in `answerText`: `settle?`, then `mix?`, then the test. Then all requests but the six with a pair run exactly as today, and the two slower ones don't arise. Using it for everything would be more uniform, but costs those two.

## 5. Checks

**Commands:** `scripts/m115/measure.py DIR ways`, `cases`, `client`, the keys to repeat, and `summary`; about 25 minutes on a quiet machine. **Raw data:** the `.tsv` files and `summary.txt` there.

**Axioms:** `mixed_eq` and `mixed_settled` depend on `propext`. **Assumptions:** none beyond the theorems' own.

**Failures of the rules fixed before:**

- One case with a huge `z` took 561 ms, over the limit of half a second: `lo` as 300 successors, for the value 600. The time goes into `lo`, which a guard reads.
- The two slower requests of section 3.
- A first run of the cases had the two inputs swapped. It was thrown away and is kept as `cases-swapped.tsv`.

**Also in this change:** `REPORT-M103.md` said that no client request gets slower. It now names the two that do.

**Open:** a real request that mixes a large number with another form.
