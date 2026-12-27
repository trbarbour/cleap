# Report: step CA26S (how many payments a fuel buys, without a walk along the line)

27 December 2026 · Claude for Timothy Barbour · Brief: CA26S in `doc/TASK-AGDA-CA26.md` (PR 975) · Builds on [CA25L](REPORT-CA25L.md), [CA25M](REPORT-CA25M.md) and [CA24G](REPORT-CA24G.md) · Trace [`doc/trace/CA26S.md`](../trace/CA26S.md) · Base `8ed1a24ee1e9a7343b0d68d5f42c4fe82ea14054`, the first `main` with CA25L and CA25M · Sources [`agda/clients/CA26S/`](../../agda/clients/CA26S), [`agda/test/refused/CA26S/`](../../agda/test/refused/CA26S), [`agda/ca26s/`](../../agda/ca26s)

## 1. Answer

**The review's count is right for all inputs.** For `a·x + d·y = t` with any two worths above 0, every target, both bounds and every fuel, the number of affordable payments comes from five numbers by at most 44 operations. So does the stretch of the line where they are. The list isn't walked.

| | For 200,001 solutions, coins of 2 and 3 |
| --- | --- |
| The first search, once | 0.0035 ms |
| One count after it | 0.002 ms |
| One walk along the solutions instead | 24 ms |

**The first search is the part that can be long.** With coins of 100,000 and 100,001 it makes 200,000 tests and takes 13 ms. 1,000 counts after it add about 1 ms.

**More fuel brings only the new payments, in their place** (`Updates.update-right`):

| Price along the line | New payments go |
| --- | --- |
| rises, `a < d` | behind the old ones |
| falls, `a > d` | before the old ones |
| level, `a = d` | each part has its own: first, between, last |

## 2. A finding about the landed enumeration

**CA25L's `line₂`, as compiled, looks for the step again at every solution,** up to three times. Its proofs aren't affected: the list is the right one. For coins of 1,000 and 1,001 a list of 1,001 solutions takes 3,002,000 tests instead of 1,000, and 172 ms instead of 0.7.

The cause is that the step is a definition with parameters, which GHC evaluates anew at each use. `Line.prepare` computes it once and hands it on. `points (prepare …)` is proved to be the same list (`Points.points-are`), so a client can use it instead. CA25L's report says "one step for each solution", which holds for steps of the walk, and not for the tests behind them.

## 3. How the count works

**Five numbers** describe the line: the first solution (x₀, y₀), the step `k` that x falls by, the gain `j` that y rises by, and the number `n` of solutions. As in the review, `n` is one more than the smaller of ⌊x₀ / k⌋ and ⌊(c - y₀) / j⌋.

**Between the ends both numbers are above 0,** so the price of solution `i` is linear:

> price(i) + x₀ + y₀ + i·j = b + c + 2 + i·k

It is stated without subtraction (`Right.price-is`). The slope is decided first, and only then is one step taken from the other.

| Slope | The affordable ones between the ends |
| --- | --- |
| `k > j` | from 1 up to a quotient |
| `k < j` | from a quotient, rounded up, to the last |
| `k = j` | all or none |

**The two ends are tested directly.** A 0 saves one unit there, and the formula would be wrong (`Controls.ends-not-linear`). A single solution is one end and is tested once.

`Right.counted-right` and `answers-right` connect this with CA25L's draws, and `Updates.change-listed` with the generated `change`. CA26L's generated `2·x + 3·y = t` isn't on the base, and is the next one to connect.

## 4. Updates

An update needs the five numbers, the old fuel and the new one. It makes no old row.

For a rising or falling price CA25L's theorem says that the answers are a front or an end of the line, so the new ones are one stretch next to it.

**Level is a case of its own.** `x + y = 2` with bounds 2 has (2, 0) and (0, 2) at fuel 3, and (1, 1) comes between them at fuel 4. No list behind or before the old ones is right (`Controls.always-behind`; refused `AlwaysBehind`).

## 5. Cost

**Proved** (`Work`), with one operation for each `+`, `-`, `*`, quotient, comparison or test for 0, whatever the size of the numbers:

- the first search makes at most `d - 1` tests for the step and `d` for the first solution, so at most `2·d - 1` (`search-few`);
- a count takes at most 44 operations (`counted-cost`).

**Counted** in compiled code ([`recorded.txt`](../../agda/ca26s/recorded.txt)): the first search makes exactly the tests that a separate formula says. Eleven counts after it make no further test, and two points each.

**Measured**, in ms with collections, median of seven rounds (range):

| Coins | Solutions | First search | With 1 count | With 1,001 counts | With 1 walk of the points | CA25L's list, 1 walk |
| --- | --- | --- | --- | --- | --- | --- |
| 2 and 3 | 200,001 | 0.0035 (0.0031-0.0070) | 0.0035 (0.0032-0.0044) | 1.95 (1.80-2.75) | 23.8 (23.0-44.7) | 99.1 (96.3-101.9) |
| 3 and 2 | 200,001 | 0.0034 (0.0030-0.0054) | 0.0034 (0.0031-0.0053) | 2.74 (2.06-2.88) | 23.8 (23.1-37.7) | 63.5 (60.9-90.7) |
| 1 and 1 | 200,001 | 0.0034 (0.0028-0.0048) | 0.0032 (0.0029-0.0041) | 1.93 (1.79-2.05) | 25.2 (24.9-26.2) | 30.4 (28.9-39.3) |
| 600 and 1,000 | 40,001 | 0.0038 (0.0033-0.0052) | 0.0037 (0.0034-0.0076) | 1.90 (1.74-2.09) | 5.34 (4.94-7.57) | 42.0 (41.8-42.3) |
| 1,000 and 1,001 | 1,001 | 0.16 (0.15-0.17) | 0.16 (0.15-0.20) | 1.43 (1.27-1.83) | 0.66 (0.58-0.84) | 172 (162-203) |
| 100,000 and 100,001 | 101 | 12.7 (12.2-16.6) | 13.5 (12.7-20.8) | 13.8 (13.3-19.1) | 12.9 (12.8-16.7) | 1,673 (1,581-1,866) |

Every column includes the first search, and reading and printing the request. The first search also prints five numbers, so one count more isn't visible beside it. For 101 solutions the count saves nothing: there the search is all.

Allocation is in [`table.txt`](../../agda/ca26s/table.txt): 0.01 MB for a count and 104 MB for a walk of 200,001 points. Live data stay below 0.15 MB with counts and reach 1.7 MB with a walk ([`memory.txt`](../../agda/ca26s/memory.txt)).

## 6. How it was measured

- **Correctness first.** 102,448 compiled requests agree with a model in Python that tries all pairs within the bounds and prices each. It knows no step and no first solution. They cover 17,064 small lines with worths 1 to 6, at every fuel up to one more than both bounds: 185,436 counts by each of four ways. 8,464 of the lines are empty, 6,346 have one solution, 631 have a tie and 2,844 have equal coins.
- **Four faulty rules** differ from the model on 1,025 to 6,346 of these lines.
- **Counts** come from a program of its own (`-O0 -fhpc`), one process for each request. The runner fails if a count walks the line.
- **Times** come from GHC's runtime, with Agda's usual flags and `-rtsopts`: 30 requests, in the opposite order in every second round, after a warm-up. Quick requests are repeated within one process, up to 2,000 times. The start of the process, 0.29 ms, isn't counted. Every output was compared. The limits of 60 s and 4 GB weren't reached, and nothing else of mine ran.
- **Live data** are the most that a full collection found, one after each 256 kB of allocation.
- Intel Xeon at 2.1 GHz with four processors. Samples in [`raw.csv`](../../agda/ca26s/raw.csv).

## 7. Cases

By `refl` in `Controls`: 2 and 3 with five solutions, rising and falling; equal coins of 1 and of 3; the review's tie at 9; no solution, by the target and by the bounds; one solution; 4 and 6, whose step is 3 and not 6; and a line of 1,000,001 solutions.

| Faulty rule | Refuted by | Passes for |
| --- | --- | --- |
| The linear price holds at the ends | `ends-not-linear`; refused `LinearEnds` | the points between, `between-linear` |
| New answers always follow the old ones | `always-behind`; refused `AlwaysBehind` | a rising price |

## 8. Limits

- The first search can still take up to `2·d - 1` tests. A divisor computed by Euclid's algorithm would make it short. That needs a proof of its own and isn't tried.
- The 44 operations are for a count. An update makes up to three counts, and then the new rows. That sum is seen from the definition, and not stated as a theorem.
- Two worths, both above 0.

## 9. Recommendation

**Use `prepare` once for a query and keep its five numbers.** Then counts, pages by number and updates need no list. For the plain list use `points (prepare …)` rather than `line₂` if the second worth is large.

No decision of Tim's is needed for this step to land.

## 10. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca26s/run.py check'` compares and counts, in about 2 minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca26s/run.py table agda/ca26s/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca26s/roots.txt)`: passed.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its eight parts run in CI, and not here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes or unresolved assumptions. Trusted besides: GHC, its counters, and the Python model.
