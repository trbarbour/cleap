# Report: step CA24E (the start of the fee enumerator)

26 December 2026 · Claude for Timothy Barbour · Brief: CA24E in `doc/TASK-AGDA-CA24.md` (PR 866) · Builds on [CA23M](REPORT-CA23M.md) · Trace [`doc/trace/CA24E.md`](../trace/CA24E.md) · Base `01be3ec847ba15075c2f918e327ed5881e20bc81` · Sources [`agda/clients/CA24E/`](../../agda/clients/CA24E), [`agda/test/refused/CA24E/`](../../agda/test/refused/CA24E)

## 1. Answer

**CA23M's direct list finds its start with at most three tests,** for every target, both bounds and every fuel. This was only observed until now (`Bound.at-most-three`). Three are needed, for example at target 121, bounds 120 and 60, fuel 100.

**The whole list costs at most four questions more than it has payments** (`Bound.all-work`): three tests of the fuel, one step for each payment, and one that finds too many ones.

## 2. What is counted

`Counted.paymentsᶜ` has the equations of `CA23M.Direct`, with two numbers beside the list:

- `tests`, how often `paid-for` is asked. That is what the search for the start does.
- `steps`, how often `going` compares the ones with their bound. That is what the list does.

`Counted.erased` proves that the list beside the numbers is CA23M's `payments`. `steps-bound` proves that the steps are as many as the payments, or one more.

**This counts questions, not machine time.** One test is five additions, two signs and one comparison. The start takes one quotient, two minima, one product, two sums and two differences. All of that is a fixed number of operations. Each costs more with longer numbers: with `n` bits, additions and comparisons grow like `n`. In compiled code these are GHC's big integers. The numbers are a property of the equations; that the compiled program enters `tries` as often was counted in CA23M for its 12 requests (`agda/ca23m/recorded.txt`, at most 3).

## 3. The argument

Let `r = t - 1`. Every candidate has `x + 2y = r`, and the fuel pays for it if

> `b + c + y + [x > 0] + [y > 0] ≤ m + r`.

The start has at most `(m + r) - (b + c)` twos, so it leaves out only the last two terms. They are worth at most two, and each step down saves one.

- **No twos at the start:** one test, and nothing below.
- **One:** at most two tests.
- **Two or more:** the difference is at least 2, so it isn't cut off at 0. Two steps down the price fits (`Bound.paid-two-below`), so the third test succeeds.

## 4. Cases

All by `refl` in `Controls`. Tests and steps are written by hand.

| Target, ones, twos; fuel | Tests | Steps | Payments |
| --- | ---: | ---: | --- |
| 121, 120, 60; 100: start 40, first paid number 38 | 3 | 39 | 39 |
| 5, 4, 2; 4: the smallest with three tests and a payment | 3 | 1 | `(4 , 0)` |
| 5, 0, 2; 0: the smallest with three tests | 3 | 1 | none |
| 3, 2, 1; 2 | 2 | 1 | `(2 , 0)` |
| 5, 4, 2; 6: the price | 1 | 3 | all three |
| 0, 4, 2; 6: nothing is owed | 0 | 0 | none |
| 5, 4, 2; 0: the difference is cut off at 0 | 1 | 0 | none |
| 10, 4, 2; 6: the fuel pays, but there are too many ones | 1 | 1 | none |

"Smallest" is by the sum of the four numbers, from an enumeration in Python up to 11 each.

**The faulty start** leaves out the difference and begins at the most twos that fit the target. It returns the same list on the example, and takes 23 tests instead of 3, and 61 for fuel 60 (`from-the-top`). So the comparison of lists doesn't notice it, and the bound does.

## 5. Limits

- The bound is for this guard, where one two less is two ones more. For a coin worth 1 the price can rise again, and nothing here applies.
- The counted functions are a private copy. `erased` links the lists by proof. That the copy counts what the original does is by reading: the equations are the same.
- Nothing was compiled or timed in this step.

No decision of Tim's is needed for this step to land.

## 6. Reproducing this

- `agda/caf2/run.sh roots $(grep '^clients' agda/ca24e/roots.txt)`.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
