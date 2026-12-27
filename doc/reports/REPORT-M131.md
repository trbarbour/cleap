# Report: step M131 (step M103's proof, then step M115's mix, then the test)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1017.md`, M131 (PR 1033) · base: d6dcdf9a (which has PR 1023), Lean 4.36.0 · module: `Cleap/Bridge/M131Route.lean` · tests: `Cleap/Tests/M131Tests.lean` · trace: `doc/trace/M131.md` · the rules were written down before the measurements, in `scripts/m131/PROTOCOL.md`

**The three ways in this order cost nothing that can be measured, and each request takes the predicted way:** 208 of the 216 client requests the proof, 6 the mix, 2 the test. All 216 together take 137.6 s, against 139.0 s as the command is. No message changes.

**The gain is where step M115 promised it:** an input with an unused 10^30 beside one that isn't written as a number, and now also a pair with 10^30 in it. The command gives up on these today; it would answer in 0.04 to 0.5 s. No client request is of this kind.

**Four requests were more than 100 ms slower after ten runs.** They take the proof, so they run the same steps in both ways. Their difference is chance: the command differs from itself by as much (section 3).

A study: no table and no command changes.

## 1. Which way each request takes

| Way | Inputs | Requests |
| --- | --- | ---: |
| proof (M103) | all are written as numbers | 183 |
| proof (M103) | none | 25 |
| mix (M115) | a pair of two numbers | 5 |
| mix (M115) | a pair of an unknown and a number | 1 |
| test | an unknown | 2 |

- **The way of each request** is in `scripts/m131/routes.tsv`, with the numbers, the numbers in pairs, the unknowns and the other tested parts of its inputs.
- **Looking for a way** takes 1.9 ms for the proof where it is found (at the median, 2.8 at most), and 0.3 ms where it isn't. The search for the mix adds 1 ms for the six with a pair and 0.3 ms for the two with an unknown.

## 2. The large cases

`lo ≤ a ≤ b`, the result `a + b`, and an input `z` that no guard reads; then four pairs that hadn't been timed as a mix before (the tutorial's `qa`). Milliseconds, the median of three; for `sum`, for any result.

| Input | Way | As it is | Three ways |
| --- | --- | ---: | ---: |
| `succ (succ 0)`, 3 | mix | 123 | 128 |
| `succ (succ 0)`, 3,000 | mix | 660 | 121 |
| `succ (succ 0)`, 10^30 | mix | gives up | 159 |
| 2, `succ` 10^30 | mix | gives up | 143 |
| 300 successors, 10^30 | mix | gives up | 277 |
| an unknown, 10^30 | mix | gives up | 40 |
| 2, 3,000 successors | mix | 634 | 651 |
| `succ (succ 0)`, 3,000 successors | test | 662 | 667 |
| 2, 10^30 | proof | 128 | 126 |
| pair `(⊥, 10^30)` | mix | 41 | 44 |
| pair `(10^30, ⊥)` | mix | gives up | 48 |
| pair `(succ 0, 10^30)` | mix | gives up | 94 |
| pair `(0, 10^30)` | mix | gives up | 73 |

- **The earlier miss** (`lo` as 300 successors, `z` = 10^30, the value 600; 561 ms in step M115) takes 468 ms at the median of ten. **Two of the ten are still over half a second** (645 and 746 ms). So it meets the limit at the median, but not every time. Its time goes into `lo`, which a guard reads.
- **A large number written as successors** is tested, so nothing is gained.
- **Pairs:** the mix also covers what step M129 proves for pairs of numbers, as `(0, 10^30)` shows.

## 3. The 216 client requests

Two rounds of all, and eight more of the 37 that looked slower or that the protocol names.

| | As it is | Three ways |
| --- | ---: | ---: |
| all requests | 139.0 s | 137.6 s |
| at the median | 173 ms | 169 ms |
| 95 in 100 are under | 2.6 s | 2.5 s |
| the longest | 20.1 s | 20.3 s |

**By way:** the six with a pair take 0.42 s together instead of 0.41, at most 6 ms more each, and at most 11% more heartbeats (`qa((⊥, 7))`, 27 ms). The two that are tested take the same time.

**More than 100 ms slower at the median of ten,** all by the proof:

| Request | As it is | Three ways | Heartbeats |
| --- | ---: | ---: | ---: |
| `round3H() any` | 3,660 ms | 4,004 ms | +0.005% |
| `nested(13, 12) any` | 2,141 ms | 2,331 ms | −0.02% |
| `round3() any` | 5,001 ms | 5,190 ms | −0.02% |
| `priced(2, 3) 3` | 20,132 ms | 20,301 ms | +0.003% |

- **Is it chance?** `nested` was slower in all ten, so I looked further. Twelve more rounds compared the command with itself and with the three ways, in the same processes. This was added after the first results were known.

| Request | The command against itself | Against the three ways |
| --- | --- | --- |
| `round3H() any` | 4,402 → 3,923 ms | 4,132 → 3,767 ms |
| `nested(13, 12) any` | 2,228 → 2,248 ms | 2,154 → 2,213 ms |
| `round3() any` | 5,493 → 5,283 ms | 5,347 → 5,351 ms |

- None of the three is more than 100 ms slower in the new rounds. **The command differs from itself by up to 480 ms** at the median of twelve.
- **`priced(2, 3) 3`** was slower in only three of its ten pairs, and wasn't run again.
- **The other named requests:** `round3H() 5`, the second exception with which step M103 was accepted beside `priced(2, 3) 3`, is 43 ms faster here. `pinnedBy(1) 1` and `under(100, 200) 49`, slower in step M115 with the mix in place of the proof, are 159 ms faster and 56 ms slower. In this order they take the proof.

**For later steps:** for requests of two seconds and more, ten runs can't tell a loss of 100 ms from chance on this machine. The rule still says what to report. A comparison of the command with itself, in the same processes, says what the report means.

## 4. If it is wanted

**One more line in `NegShow.answerText`:** after `settle?`, before the test, `mix?`. The cost isn't a reason against it. As in step M115, I would wait for a real request that mixes a large number with another form, or has one in a pair, since the command would depend on the 150 lines of `M115Parts` for it.

## 5. Checks

**Commands:** `scripts/m131/measure.py DIR routes`, `cases`, `client`, the keys to repeat, `null`, and `summary`; about 50 minutes on a quiet machine. **Raw data:** the `.tsv` files and `summary.txt` there. **Memory:** at most 3.7 GB for a process with all client requests (`memory.tsv`).

**What was timed:** the function behind the command, `NegShow.answerText`, from the elaboration of the answer to the message, in Lean's interpreter, as the command runs it. No compiled code.

**Axioms:** no new theorem. The proofs that the ways use are `settled_eq` and `mixed_eq`, which depend on `propext`. **Assumptions:** none.

**Failures of the rules fixed before:** the four slower requests, and two single runs of the earlier miss over half a second.

**Open:** a real request that needs the mix.
