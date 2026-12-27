# Report: step CA27S (generated 2x + 3y payments from one prepared line, while fuel grows)

27 December 2026 · Claude for Timothy Barbour · Brief: CA27S in `doc/TASK-AGDA-CA27.md` (PR 1016) · Builds on [CA26L](REPORT-CA26L.md) and [CA26S](REPORT-CA26S.md) · Trace [`doc/trace/CA27S.md`](../trace/CA27S.md) · Base `73dbf3ae2cf5d35c39f2c5f4be0ad9861edc186f`, a `main` with CA26L (PR 995) and CA26S (PR 1010) · Sources [`agda/clients/CA27S/`](../../agda/clients/CA27S), [`agda/test/refused/CA27S/`](../../agda/test/refused/CA27S), [`agda/ca27s/`](../../agda/ca27s)

## 1. Answer

**The generated query `2x + 3y = t` can be answered from one prepared line for as long as fuel is added.** For every target, both bounds, every first fuel and every list of grants, the client's rows and the status are exactly what the generated search returns for the sum (`Generated.after-grants`). This holds for both draw orders, from the same prepared line.

**One step is the same for every slope of the price.** The state is three runs of neighbouring payments: the first one, those between, and the last one. With more fuel each run only grows. So a step sends what the new run has before and after the old one, and keeps the new run.

**The line is prepared once,** also in compiled code: with 100 grants the step search still makes the tests of one preparation.

| Coins of 1,000 and 1,001, 1,000 grants, only counting the new rows | ms |
| --- | --- |
| One prepared line | 1.39 |
| The line prepared again for each grant | 130 |

For coins of 2 and 3 the search has 2 tests, and preparing again costs little: 3.28 ms against 1.76.

## 2. The state

| Kept | Size |
| --- | --- |
| CA26S's prepared line | Five numbers |
| The bounds and the fuel so far | Three numbers |
| A start and a length for each of the three runs | Six numbers |

No row is kept. `State.extend` makes the three new runs with one use of CA26S's `split`, sends the differences, and keeps the new runs for the next grant. A client that keeps rows puts each part's new rows before and after what it has (`State.take`). It needs no number for that.

**What is proved, for any two worths above 0:**

- a run for more fuel starts no later and ends no earlier (`Right.runs-grow`);
- what is sent makes the new parts from the old ones (`Right.step-right`);
- after any list of grants the state and the client's rows are those for the sum (`Right.follow-right`), and they are the answers of CA25L's two draws (`Generated.any-worths-after`).

**For the generated queries** CA26L's list and the prepared line are shown to be one list (`Generated.payments-line`). Then `at-fuel` gives rows, order and status for all three forms of the query.

## 3. Two traps

**CA26S's middle can't be extended as it is.** If a falling price allows no point between the ends, its `split` gives an empty run whose start lies behind the line. As a list that is right. As a state it isn't: for 24 with coins of 3 and 2 the next grant would send 15 points before the first one instead of 1 (`Controls.no-cap`; refused `UncappedStart`). `State.placed` keeps the start at the last point.

**The split has to be renewed at each step.** A session that adds the fuel and keeps the runs of its opening is right for the first grant and sends rows again at the second one (`Controls.stale-sends-again`; refused `StaleSplit`).

## 4. How much of this do 2 and 3 need?

Less than the general state. Their price rises, so new rows always go behind the old ones, and **a client may keep one plain list** (`Generated.only-behind`). With the coin of 3 drawn first they always come before them, and a client that appends is wrong (`Controls.always-behind`).

The three parts matter for equal coins. There the two ends can come first and all others between them later. No generated query with two equal worths above 1 has landed; for `x + y = t` the result here is about the two draws only.

## 5. Cases

By `refl` in `Controls`, each with three grants one after the other:

| Case | What comes |
| --- | --- |
| 24, five payments, coin of 2 first | (9, 2); then (6, 4); then (3, 6) and the last one, (0, 8) |
| The same, coin of 3 first | The same rows from the other end |
| 9 with bounds 3, two payments at price 4 | Both with the first grant, then nothing |
| No payment | Nothing, three times |
| One payment | It comes once, as the first part, or as the last one in the other order |
| Coins of 3 and 2, falling price | Each new row before the old ones |
| Coins of 1 and 1, level price | The two ends, then the three between them, then nothing |

## 6. Counted and measured

**Counted** in compiled code ([`recorded.txt`](../../agda/ca27s/recorded.txt)), for four lines with 1, 3, 10 and 100 grants:

| Coins of 101 and 103, 100 grants | Tests for the step | Tests for the first payment | Splits | Points made |
| --- | --- | --- | --- | --- |
| Session, either draw order | 102 | 69 | 101 | 210 |
| The line prepared again for each grant | 10,302 | 6,969 | 101 | 202, for the ends alone |

A session makes each of its rows once and two points more for each split, to price the ends. The runner fails if any of these numbers is different.

**Measured**, in ms with collections, median of seven rounds (range):

| Coins | Payments | Session, 10 grants | Second coin first | All rows again, 10 grants | Numbers only, 1,000 grants | Line prepared again, 1,000 grants |
| --- | --- | --- | --- | --- | --- | --- |
| 2 and 3 | 200,001 | 189 (177-260) | 205 (177-254) | 1,002 (948-1,355) | 1.76 (1.30-2.18) | 3.28 (2.72-3.98) |
| 1 and 1 | 200,001 | 169 (155-237) | 177 (156-226) | 1,708 (1,549-1,798) | 1.44 (1.11-1.89) | 2.73 (2.12-5.64) |
| 1,000 and 1,001 | 1,001 | 1.93 (1.41-2.46) | 1.87 (1.51-2.91) | 8.95 (8.09-11.50) | 1.39 (1.26-1.96) | 130 (126-178) |

The first three columns print every row that they send, and the printing is most of their time. "All rows again" prints each row up to eleven times.

**Against the generated search itself**, for a small target of 120 with 21 payments and three grants: 0.034 ms for a session, and 626 ms for four searches. With the coin of 3 first it is 0.037 against 427. The searches try all pairs, so this gap grows with the bounds.

Live data stay below 0.1 MB for a session ([`memory.txt`](../../agda/ca27s/memory.txt)), since it hands its rows on. A client that keeps all rows needs room for them. That isn't measured.

## 7. How it was measured

- **Correctness first.** 133,218 compiled requests with 852,372 grants agree with a model in Python that tries all pairs within the bounds and prices each. It knows no step, no split and no session. A client written in Python puts the parts together and is compared after every grant. The generated searches ran for 1,197 lines of coins 2 and 3, at every fuel.
- **What the grid holds:** 10,300 small lines with worths 1 to 5. 4,420 are empty, 4,272 have one payment, 479 have a tie and 2,060 have equal coins.
- **Four faulty rules** are wrong for 100 to 2,070 of the 20,600 small requests.
- **Counts** come from a program of its own (`-O0 -fhpc`), one process for each request.
- **Times** come from GHC's runtime, with Agda's usual flags and `-rtsopts`: 20 requests, in the opposite order in every second round, after a warm-up. The start of the process, 0.29 ms, isn't counted. Every output was compared. The limits of 60 s and 4 GB weren't reached, and nothing else of mine ran.
- **One correction on the way.** The first version of the program joined each output into one text, which copies the rest at every row: 6 s for a session of 200,001 rows. It now prints small pieces. The figures above are from the corrected program.
- Intel Xeon at 2.1 GHz with four processors. Samples in [`raw.csv`](../../agda/ca27s/raw.csv).

## 8. Limits

- That the line is prepared once is counted, and not a theorem. The theorem says that the line in the state stays the same (`Generated.line-kept`).
- CA26S's bound of 44 operations is for a count. A step makes one split and three differences. Their sum isn't stated.
- A client that appends to a long list pays for walking it, unless it hands its rows on.
- Nothing is said about lost or repeated deliveries.

## 9. Recommendation

**For a query whose fuel grows, keep the prepared line and the three runs.** It is one rule for all worths, and correct for both draw orders. For 2 and 3 alone a plain list and the count are enough on the client's side.

No decision of Tim's is needed for this step to land.

## 10. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca27s/run.py check'` compares and counts, in about 4 minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca27s/run.py table agda/ca27s/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca27s/roots.txt)`: passed.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its parts run in CI, and not here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes or unresolved assumptions. Trusted besides: GHC, its counters, and the Python model.
