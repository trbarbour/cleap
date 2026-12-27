# Report: step CA29P (a comparison of numbers that doesn't count down)

27 December 2026 · Claude for Timothy Barbour · Brief: CA29P in [`doc/TASK-AGDA-CA29.md`](../TASK-AGDA-CA29.md) · Builds on [CA27L](REPORT-CA27L.md) and [CA28T](REPORT-CA28T.md) · Trace [`doc/trace/CA29P.md`](../trace/CA29P.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29P/`](../../agda/clients/CA29P), [`agda/test/refused/CA29P/`](../../agda/test/refused/CA29P), [`agda/ca29p/`](../../agda/ca29p)

## 1. Answer

**Agda's builtin `_==_` can take the place of the slow comparison, and the answer is the same on every list.** CA27L's `recognise` says which slice of x + y = t some rows are. Its `_is_` counts both numbers down to 0. The builtin has the same four equations, so the proof that they agree is four lines (`Right.builtin-agrees`). `Right.which-right` carries it to the whole recogniser, for all targets, bounds and rows, right or forged.

| Rows | CA27L's comparison, ms | The builtin, ms |
| --- | --- | --- |
| 10,001, all right | 914 | 0.94 |
| 10,001, the last one wrong | 911 | 1.16 |
| 101, with numbers about 1,000,000 | 1,717 | 0.0087 |
| 100,001, all right | stopped at 60 s | 16.3 |

**CA28T's comparison agrees as well** (`double-agrees`). It makes two tests in place of one and takes 14 to 63% longer. CA28T doesn't need to change.

## 2. The replacement

`Recognise.With` is CA27L's recogniser with the comparison left open. Any comparison that agrees with `_is_` on all pairs of numbers gives the same recogniser (`Right.which-same`). So CA27L's two theorems hold for the fast one without a new proof about slices:

- what it names is that slice (`named`);
- every slice of the generated search has its name (`every-slice`).

A comparison that only tests "at most" is as fast and wrong. It takes (0, 4) for (0, 3) in the last row (`Controls.loose`). Agda refuses it as an instance (`OnlyAtMost`).

## 3. What the cost depends on

**CA27L's comparison costs by the numeric value.** For n right rows of a line with target t it is entered n (t + 2) times (`Work.right-rows`). A line with all its rows has t + 1 of them, so the work grows with the square of the target.

**The replacement makes at most four comparisons for each row,** whatever the numbers are (`Work.which-most`): two with the whole line and two with its ends.

**These bounds count comparisons, and not machine steps.** One builtin comparison still reads both numbers. Up to 64 bits that is a machine word. For larger numbers it can take one step for each word, so at most in proportion to the number of digits.

| 101 rows, numbers about | CA27L's, ms | The builtin, ms |
| --- | --- | --- |
| 1,000 | 1.90 | 0.0085 |
| 1,000,000 | 1,717 | 0.0087 |
| 1,000,000,000 | stopped at 60 s | not measured |
| 10^30 | not tried | 0.0173 |

At 10^30 the numbers no longer fit into a machine word, and making and printing them takes longer too.

## 4. Compiled

**The generated code** of `_is_` takes 1 from both `Integer`s and calls itself. `_==_` becomes one comparison of two `Integer`s.

**Counted** ([`recorded.txt`](../../agda/ca29p/recorded.txt)): for 1,001 rows and target 1,000, `_is_` is entered 1,003,002 times, exactly 1,001 × 1,002. The replacement never enters it, and goes along the rows as often as CA27L does.

**Measured**, median of seven rounds (range), in ms with collections:

| Rows | CA27L's | Builtin | CA28T's two tests | Rows made and counted only |
| --- | --- | --- | --- | --- |
| 1,001, target 1,000 | 9.55 (9.48-9.83) | 0.0803 (0.0773-0.1203) | 0.11 (0.11-0.12) | 0.0206 (0.0185-0.0312) |
| 10,001, target 10,000 | 914 (901-922) | 0.94 (0.92-0.98) | 1.30 (1.27-1.34) | 0.28 (0.25-0.29) |
| 100,001, target 100,000 | over 60,000 | 16.3 (15.9-16.9) | 18.6 (18.1-19.4) | 6.77 (6.43-7.25) |
| 10,001, last one wrong | 911 (906-930) | 1.16 (1.13-1.20) | 1.56 (1.55-1.59) | |
| 10,001, first one wrong | 0.23 (0.21-0.26) | 0.0073 (0.0063-0.0099) | 0.0072 (0.0062-0.0114) | |

**Making the rows oneself is cheaper than checking them.** The last column makes the whole line and counts it. All other columns include making the rows that are checked, because the program has to get them from somewhere. A check also makes the line that it compares with. So `recognise` is of use only for a client that wants to know whether rows from elsewhere are right.

Allocation for 10,001 rows is 3,204 MB with CA27L's comparison and 3.7 MB with the builtin ([`table.txt`](../../agda/ca29p/table.txt)). Live data differ little ([`memory.txt`](../../agda/ca29p/memory.txt)).

## 5. How it was measured

- **Correctness first.** 11,766 compiled requests agree with a model in Python that tries all pairs within the bounds. 2,928 are small lists: targets 0 to 8, bounds 0 to 5, the whole line, its ends, and every single row changed, left out or doubled. Of these 1,220 are no slice. 18 lists are long or have numbers above 64 bits.
- **A faulty comparison is noticed.** One test for "at most", in one direction or the other, would take 436 of the 1,220.
- **Counts** come from a program of its own (`-O0 -fhpc`), one process for each request. The entries of `_is_` were predicted by the model, and agree.
- **Times** come from GHC's runtime with Agda's usual flags and `-rtsopts`: 28 requests, in the opposite order in every second round, after a warm-up. Quick requests are repeated within one process, up to 5,000 times. The start of the process, 0.23 ms, isn't counted. Every output was compared. The two requests that take too long were tried once each and stopped at 60 s. The heap limit of 4 GB wasn't reached, and nothing else of mine ran.
- Intel Xeon at 2.1 GHz with four processors. Samples in [`raw.csv`](../../agda/ca29p/raw.csv).

## 6. Limits

- The compiled `_==_` is GHC's. That it agrees with Agda's equations is trusted, as for every builtin here.
- Changed rows are changed in one place. Forging in several places is covered by the theorem, and not by the measured cases.
- The recogniser still compares with the whole line before it tries the ends.

## 7. Recommendation

**Put `_==_` into CA27L in place of `_is_`, if that module is touched again.** Its proofs `is-right` and `is-self` then hold by the same equations. Nothing that runs in the installed clients uses `recognise`, so there is no hurry. CA27L is unchanged here.

For new steps: **use `_==_` for numbers that aren't small.** A comparison written by recursion looks harmless in proofs and is slow when compiled.

No decision of Tim's is needed for this step to land.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca29p/run.py check'` compares and counts, in about 2 minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca29p/run.py table agda/ca29p/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca29p/roots.txt)`: passed.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its parts run in CI, and not here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes or unresolved assumptions. Trusted besides: GHC, its counters, and the Python model.
