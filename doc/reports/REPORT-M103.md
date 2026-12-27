# Report: step M103 (a proof in place of the test for total inputs)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-867.md`, M103, which is P1 of `REPORT-M91.md` · base: step M81A (PR 913), Lean 4.36.0 · modules: `Cleap/Bridge/NegSettled.lean`, `NegShow.lean` · tests: `Cleap/Tests/M103Tests.lean` · trace: `doc/trace/M103.md`

**`#logic_neg_show` no longer counts an input that no guard reads, however large it is.** With such an input of 10^30 it answers in 0.14 s. Before, it took 0.8 s at 3,000 and gave up at 30,000.

**All 216 client requests keep their messages, and together they take 1% less time. Two are slower at the median:** `priced(2, 3) 3`, 26.0 s instead of 25.0, and `round3H() 5`, 10.1 s instead of 9.8. Tim's condition was that none gets slower. Tim was shown both and accepted them (`doc/DECISION-M103.md`, PR 1015).
*(Corrected in step M115: this paragraph said that no request gets slower.)*

## 1. What changes

Every reply first tests that its input is total, which means that it has no unknown part. The test counts each input. Where the request writes every input as a number, `Val.ofNat n`, a proof now takes the test's place. The proof is one theorem for all numbers (`written`), so nothing is counted.

1. The command looks how each input is written. It unfolds the client's definitions, but not the number.
2. If all are numbers, it reads the reply without the test (`settled`). That can't be stated without the proof.
3. `settled_eq` says that this is the same reply. The kernel confirms the displayed record **for the user's own answer**, through this equation.

If one input is written in another way, such as `.succ (.succ .nzero)`, or if it isn't total, the test stays for the whole request. No table, rule, search or syntax changes.

## 2. The 216 client requests

The command made each message with the test and with the proof, right after each other, in one process and in turned order. A request counts with the median of four runs, or of twelve for the 27 that looked slower after four.

| | With the test | With the proof |
| --- | --- | --- |
| all requests | 187.1 s | 185.2 s |
| at the median | 222 ms | 220 ms |
| Lean's heartbeats, all | 1,139.6 million | 1,136.3 million |

- **Messages:** the same in each of 1,296 pairs.
- **By the rule fixed before, two requests are left:** `priced(2, 3) 3` with 26.0 s instead of 25.0, and `round3H() 5` with 10.1 instead of 9.8. I take that for noise. Their single pairs differ by up to 4.8 and 2.3 s, and up to 6.6 s, in both directions.
  Lean does the same work for them: 154.4 and 154.4 million heartbeats for the first, 60.4 and 60.4 for the second.
- **Heartbeats** count the small allocations of the elaborator and the kernel, and don't depend on the machine's speed. The largest growth is 3.1%, in a request of 0.25 million. Above 5 million none grows by more than 0.3%. `part(1000, 499, 499)` falls by 17%.

A first comparison of two builds in separate processes was thrown away: the machine's speed changed by up to a quarter between rounds (`PROTOCOL.md`).

## 3. Large inputs

Step M91's request: `lo ≤ a ≤ b`, the result `a + b`, and an input `z` that no guard reads. Milliseconds, the median of three, each in a new process. "Depth": the command reports that Lean's recursion depth is reached.

| `lo` | `z` | any result: test | proof | the value `2 lo`: test | proof |
| --- | --- | --- | --- | --- | --- |
| 2 | 3 | 138 | 138 | 126 | 127 |
| 2 | 300 | 193 | 138 | 188 | 131 |
| 2 | 3,000 | 777 | 140 | 747 | 127 |
| 2 | 30,000 | depth | 135 | depth | 127 |
| 2 | 10^30 | depth | 140 | depth | 128 |
| 300 | 3 | 267 | 226 | 423 | 409 |
| 3,000 | 3 | 1,596 | 1,159 | depth | depth |
| 30,000 | 3 | depth | depth | depth | depth |

**An input that a guard reads is still counted**, by the rules, the search and the check. So 30,000 is still too much there. `REPORT-M91.md`, P2, says what that would take.

## 4. Wrong proofs

Nothing new is trusted: the evidence is found by an ordinary program, and the kernel checks it with the rest.

- A totality proof for an unknown input is refused.
- The settled answer to one request can't confirm the reply to another.
- If the evidence can't be found, for whatever reason, the test stays.

## 5. Checks

**Commands:** `scripts/m103/command.py DIR` (about 40 minutes), `command.py DIR work`, `scripts/m103/large.sh DIR`, on a quiet machine. **Raw data:** the `.tsv` files and `summary.txt` in `scripts/m103`.

**Axioms:** `settled_eq` depends on `propext`, `written` on none. **Assumptions:** none beyond the theorems' own.

**First failure:** the rule of 100 ms for two requests, answered by the heartbeats.

**Open:** requests of real users. The client requests are the project's own.
