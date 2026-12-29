# Report: step CA33C (a charge known before the draws, written out as a sum)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA33.md` (PR 1378), CA33C · Trace [`doc/trace/CA33C.md`](../trace/CA33C.md) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Sources [`agda/clients/CA33C/`](../../agda/clients/CA33C), [`agda/test/refused/CA33C/`](../../agda/test/refused/CA33C), [`agda/ca33c/`](../../agda/ca33c)

## 1. Answer

**A product with a number that is known before the draws needs no new package language.** For a given q the price y × q is the sum y + … + y, with q terms. `own-offer q` is a certified offer with that sum, made when q arrives. Its outcome is that of `CA31A.Charge` for every charge, budget and fuel, and after any preset decisions (`own-right`, `own-after-right`). So it is also that of CA32B's dispatch (`own-is-dispatched`).

**It pays for charges up to about 20, and beyond that only for large problems.**

| Problem | q | Written out, ms a call | Product, ordinary search |
| --- | ---: | ---: | ---: |
| run 4, up to 4 short and 2 long | 3 | 0.057 | 0.031 |
| | 20 | 0.17 | 0.035 |
| | 100 | 4.1 | 0.043 |
| | 1,000 | 2,627 | 0.5 |
| run 20, 10 short, 5 long | 3 | 0.19 | 0.20 |
| | 20 | 0.075 | 0.21 |
| | 100 | 0.31 | 0.30 |
| | 1,000 | 19 | 3 |
| run 100, 100 short, 30 long | 3 | 39 | 433 |
| | 20 | 31 | 431 |
| | 100 | 43 | 543 |
| | 1,000 | 3,027 | 2,455 |
| run 999, 120 short, 60 long, fuel 60 | 3 | 2.2 | 467 |
| | 20 | 66 | 563 |
| | 100 | 110 | 1,039 |
| | 1,000 | 510 | 6,401 |

(Medians of seven rounds, without the start of 3.9 ms. The rows come from the longest sequence measured, of 100, 10 or 1 calls. At 1,000 all are single calls.)

**So the program has a limit.** `ask-up-to` compares q with it before any sum is made, and a larger q gets the ordinary search. The limit changes the work and never the outcome (`up-to-right`). I suggest 20: in these cases it loses at most 0.14 ms a call.

## 2. Compared with CA32B

For the charges 0, 1 and 2 the programs written out ARE the generator's for `fit`, `joined` and `heavy` (`the-generator's`, by `refl`). They take the same steps, allocate the same, and the times agree within the noise. A charge of 3 is new: CA32B leaves it to the ordinary search.

| Steps of the search, run 100 | q = 0 | 1 | 2 | 3 | 20 |
| --- | ---: | ---: | ---: | ---: | ---: |
| written out, with the solver | 3,731 | 4,061 | 4,047 | 3,897 | 4,034 |
| CA32B | 3,731 | 4,061 | 4,047 | 157,469 | 156,625 |

## 3. Setup and inner work

**Making the sum costs almost nothing:** 0.001 ms at q = 3, 0.04 ms at q = 1,000 and 3.3 ms at q = 100,000. This was measured by itself, with a request that makes the sum and counts its terms.

**The solver is what costs.** It takes few steps, but between q = 200 and 400 the work grows by a factor of four. Counting the entries of each function shows where: the landed `CA18B.Hints` counts, for each term, how often its variable comes in the whole list of terms. With one variable q times that is q² comparisons. Nothing here changes `CA18B`.

A first version let the sum grow to the left. Then making the list of terms took quadratic time as well. The sum now grows to the right.

**Memory:** at most 2.2 MB live up to q = 20. At q = 1,000 it's 92 MB for the largest case, against 29 MB for the ordinary search.

## 4. Controls

- **By hand:** a run of 6 with charges 0 to 4, too little fuel and none, and four presets, one with two decisions about one question. A sum of 103 terms, and a charge of a million behind the limit.
- **Compiled:** 99,798 requests agree with an account in Python that knows a long piece as 3 + q units, at charges 0 to 4, 7, 100 and 1,000,000, with two budgets, and with presets of any shape. The million is never written out. For charges of 100 and 1,000 above the limit, the count of terms made is zero.
- **Seven wrong programs,** all noticed:

| Wrong | Requests that differ |
| --- | ---: |
| one use too few | 4,802 |
| one use too many | 4,993 |
| a use of x in place of y | 7,226 |
| the decisions are forgotten | 21,068 |
| the limit isn't looked at | 0, seen in the counts of searches |
| the limit is one lower | 0, seen in the counts of searches |
| above the limit the charge is cut down to it | 576 |

- **Three refused files,** each with an accepted twin: `OneUseMore`, `AnotherProgram` and `TooDear`.

## 5. What the generator lacks

The generator reads a declaration once, before any q exists, and a package is one program for all arguments. Two things stand in the way:

1. **An offer for each value.** The sum's length depends on q, so the offer has to be a function of q. `own-offer` is that function. The generator would have to know which parameters are given before the draws.
2. **An equation between searches and not between trees.** A package must have the very tree of the generated program. The sum's tree isn't the product's: with t = 1, b = 0, c = 1 and q = 2 it has 36 choices and not 18 (`more-uses`, `not-one-tree`). The missing law is: for a numeral q, a search with y × q in the test gives the outcome of the search with q uses of y, at every fuel and after any decisions. `own-search` proves it for this problem from CA32B's `alike`. A generator would need it for any place that asks for its number.

The offer here gets round the first one by being its own source: its term is read off the package, and `Right` links it to the program with the product. So reflection vouches for nothing about it. The theorem does.

## 6. A better fallback, not tried

**The ordinary search isn't cheap for a huge charge either:** 4.7 s for run 20 with q = 1,000,000, because it computes the whole product before it sees that this is too much. A charge above the target t can't matter, since one long piece is already too long. So replacing q by the smaller of q and t + 1 should give the same outcome and bound both ways. That isn't proved: `alike` asks for equal prices, and here they only fail alike.

## 7. Limits

- The theorem is about outcomes as values, not about times. The limit of 20 comes from four problems on one host.
- It's the shape of this problem: two draws up to a bound, a sum and an equation, with the price a multiple of one draw.
- **An earlier run of the timings was stopped** by the 60 s limit, at 100 calls of run 4 with q = 1,000, and before that at 100 calls with a million. These are now single calls. In the recorded run nothing was stopped.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca33c/run.py check'`, and `fault`, `memory`, `measure 7 raw.csv`. They take 2, 6, 8 and 15 minutes.
- Startup, ranges, allocation and all samples are in `agda/ca33c/recorded/`. Live memory is sampled at small collections.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca33c/roots.txt)`. Inventory: `agda/caf3/inventory/CA33C.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=5a3df3da925f27308e7ec899c02aec2e32423e3e agda/scripts/check.sh`. CI runs all of it, but not `run.py`.
- Trusted: Agda and GHC of the pin, and the driver's one postulate for input and output.
