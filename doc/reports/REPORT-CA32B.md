# Report: step CA32B (a few charges, chosen at run time)

28 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA32.md` (PR 1315), CA32B · Trace [`doc/trace/CA32B.md`](../trace/CA32B.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32B/`](../../agda/clients/CA32B), [`agda/test/refused/CA32B/`](../../agda/test/refused/CA32B), [`agda/ca32b/`](../../agda/ca32b)

## 1. Answer

**A connector charge that arrives at run time can use CA31A's fixed offers, and no caller sees a difference.** `ask-any` sends the charges 0, 1 and 2 to the offers of `fit`, `joined` and `heavy`. Any other charge gets the ordinary search of the variable program. For every charge, fuel and budget of the solver the outcome is that of the variable program: the pairs in their order, each as often, and the status (`ask-any-right`).

**This holds after any preset decisions too** (`ask-any-after-right`), also when they decide a draw only in part. The keys of the two draws are at the same places in all four programs, and Agda checks that.

**It pays by the size of the problem and not by the number of calls.** The dispatch has no preparation that later calls would share.

| Problem | One call, dispatched | Variable program | Saved for a call |
| --- | ---: | ---: | ---: |
| run 4, up to 4 short and 2 long | about 0.07 ms | about 0.04 ms | −0.02 to −0.03 ms |
| run 20, 10 short, 5 long | 0.15 to 0.20 ms | about 0.22 ms | 0.01 to 0.07 ms |
| run 100, 100 short, 30 long | 40 to 48 ms | 460 to 500 ms | 420 to 450 ms |
| run 999, 120 short, 60 long, fuel 60 | 1.7 to 2.2 ms | 510 to 680 ms | 500 to 680 ms |

(Charges 0 to 2. The first two rows are from 100 calls in one process and the others from 10. The start, 4.1 ms, is taken off, except in the last column, where it cancels.)

**A charge of 3 falls back,** by definition (`falls-back`) and in the counts of the compiled program.

## 2. What is dispatched

| Charge | A long piece takes | Goes to |
| ---: | ---: | --- |
| 0 | 3 | `fit-offer` |
| 1 | 4 | `joined-offer` |
| 2 | 5 | `heavy-offer` |
| q ≥ 3 | 3 + q | the variable program, ordinary search |

`Dispatch` has two functions of four lines, for fresh calls and for calls after decisions. The generator, its offers and the packages are unchanged.

## 3. Why the outcomes agree

The four programs draw x and y in the same way. They differ in the price of the long pieces: y + (y + y), and then nothing, y, y + y, or the product y × q. Three facts are enough, and none says what the search returns:

1. **One draw, two readers** (`one-draw`). If two readers of a draw agree on each number that it can be, the searches agree. This holds at every fuel and after any decisions: an open question costs both one unit, and a decided one costs neither anything.
2. **Later uses are free.** After its draw, y is known wherever it occurs, also in the product. So the price is its value (`priced`).
3. **The values are equal:** y × 0 = 0, y × 1 = y and y × 2 = y + y (`times-0`, `times-1`, `times-2`).

`alike` is the general form. It takes any two prices, made of uses of y, sums, and products with a number, whose values are equal. So another charge would need its offer and one equation.

**Fuel needs no correction.** The variable program uses y more often, but never pays for it.

## 4. Controls

- **By hand:** a run of 6 with each charge from 0 to 4, one question too few, no pieces at all, and presets that leave part of a draw open.
- **A wrong charge:** a caller that sends 1 to the offer for 2 gives another outcome (`wrong-charge`), and so no agreement can be proved (`no-agreement`). Without long pieces nobody sees the mistake (`hidden`).
- **Three refused files,** each with an accepted twin: `WrongOffer`, `WrongPrice` (the equation for 2, used for 1) and `NotTheSameProgram` (`refl` is enough for a charge of 3 and not for 2).
- **Compiled:** 110,319 requests agree with an account in Python that knows a long piece as 3 + q units. They have charges 0 to 4, budgets 0 and 9, and 59,246 of the dispatched ones have presets of any shape.

**Six wrong dispatches,** all noticed:

| Wrong | Requests that differ |
| --- | ---: |
| charge 0 goes to the offer for 1 | 664 |
| charge 2 goes to the offer for 1 | 870 |
| charge 3 goes to the offer for 2 | 920 |
| charge 1 goes to the offer for 2 after decisions | 1,200 |
| charge 1 forgets the decisions | 5,600 |
| charge 1 isn't dispatched | 0, seen in the counts of searches |

## 5. Sizes

| Module | Lines of code | Source, bytes | Interface, bytes | Generated Haskell, bytes | Seconds to check, its imports ready |
| --- | ---: | ---: | ---: | ---: | ---: |
| `CA31A.Stock`, landed | 59 | 5,181 | 118,697 | 66,916 | 7.5 |
| `CA31A.Charge`, landed | 26 | 2,112 | 92,279 | 20,889 | 6.0 |
| `CA32B.Dispatch` | 29 | 2,118 | 39,370 | 5,477 | 4.9 |
| `CA32B.Prices`, proof | 184 | 14,261 | 274,721 | not compiled | 4.5 |
| `CA32B.Charges`, proof | 65 | 5,115 | 70,802 | not compiled | 5.2 |

- **The program doesn't grow.** With and without the six dispatching lines the executables have 3.41 MB, within 1 KB. The offers are in both, because the variable program is defined on top of them.
- **For a program that doesn't have the offers yet,** the three of them and their sources are the 67 KB of `CA31A.Stock`.

## 6. Break-even

**At run time there is nothing to earn back.** The saving for a call is about the same for 10 calls as for 1. For the problem of run 4 the dispatch never pays, and loses 0.02 to 0.03 ms a call. For run 20 it saves less than 0.1 ms. The largest two are 10 to 300 times faster.

**What is paid once is checking.** The three new modules take about 15 seconds. For run 100, 35 calls earn that back. For run 20, at 0.04 ms a call, it takes about 370,000.

**The noise:** with a charge of 3 both columns run the same search and allocate the same, and their medians still differ by up to 17%. So differences below that say nothing, and the row for run 20 with charge 2 is one of them.

**Memory:** at most 0.7 MB live in every case. For run 100 the dispatched call holds 0.6 MB and the variable one 0.4.

## 7. Limits

- **Three charges.** Each further one needs a definition, an offer, a line and an equation. The general way is a package with products, and that is a change of the generator.
- **The theorem is about outcomes as values,** not about the work before a first pair.
- **It is about this problem's two draws.** `alike` holds for any places of the two draws, and `Charges` checks this problem's.
- **One host, one build:** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags.

## 8. Recommendation

1. **Keep this as an example and not as an installed client.** It's the right shape for a caller with a few charges known in advance and problems of 100 pieces or more.
2. **If more charges are wanted, look at products in the packages first.** `alike` already covers their search.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca32b/run.py check'`, and `fault`, `size`, `memory`, `measure 7 raw.csv`. Each takes 4 to 12 minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca32b/roots.txt)`. Inventory: `agda/caf3/inventory/CA32B.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=be9e3a710e05983cd126d2d6187236abf04083e6 agda/scripts/check.sh`. CI runs all of it.
- Ranges, allocation and all samples are in `agda/ca32b/recorded/`.
- Trusted: Agda and GHC of the pin, and the driver's one postulate for input and output.
