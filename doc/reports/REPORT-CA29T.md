# Report: step CA29T (the exact price of several draws)

27 December 2026 · Claude for Timothy Barbour · Brief [CA29T](../TASK-AGDA-CA29.md) (PR 1148) · Builds on [CA28C](REPORT-CA28C.md), [CA22L](REPORT-CA22L.md) and [CA27B](REPORT-CA27B.md) · Trace [`doc/trace/CA29T.md`](../trace/CA29T.md) · Base `49c4b2cd` · Sources [`agda/clients/CA29T/`](../../agda/clients/CA29T), [`agda/test/refused/CA29T/`](../../agda/test/refused/CA29T), [`agda/ca29t/`](../../agda/ca29t)

## 1. Answer

**The prices add up.** If a program finishes several `upTo` draws one after the other, and their keys are all different, then the worst path pays exactly the sum of what CA28C says is left to pay for each. This holds after any decisions. An ordinary search ends exactly if it has fuel for this sum, which I call the bill.

- **The bill is always enough,** also if draws have keys in common and wherever a guard stops a path. Nothing has to be supposed.
- **It is needed under two premises.** The keys are different, and some path that pays all of each draw isn't stopped before the last draw with something to pay. For different keys the second premise is also necessary, so it says exactly when the bill is the price.
- **A draw that nobody reads costs nothing** and must be left out of the bill.
- **Counting open keys is too high** by the hidden ones of all draws.

This is an exact price of programs of this form. It is not a certificate for a whole query, and I propose no use of it in a client.

## 2. The program and the bill

A draw is a row of keys, as in CA28C. `drawn go end rows` finishes one draw after the other. After each one the guard `go` looks at the values so far, and either goes on or fails. The bill of the rows is the sum of `CA28C.remaining`.

| Statement, for all decisions | Supposes | Name in `Exact` |
| --- | --- | --- |
| **Fuel for the bill is enough** | nothing | `enough` |
| A decision makes no draw dearer | the key was open | `cheaper` |
| **A search that ends had fuel for the bill** | different keys, `Reaches` | `needed` |
| If one unit less isn't enough, then `Reaches` holds | different keys | `saved` |
| **So the bill is exact if and only if it is 0 or `Reaches` holds** | different keys | `reaches-exact`, `exact-reaches` |
| **Without a guard the bill is exact** | different keys | `exact-bill` |
| The count of open keys, which is CA22L's price, is the bill and the hidden keys | nothing | `counted-is-price`, `too-high-by` |

`Reaches` says that there is a value for each draw, at the end of a path that pays all of that draw, and that the guard lets these values through as long as there is more to pay. A draw can have two such values. Its last open key offers one, and the path that goes on there is no longer.

For the generated draws (`Draws`):

- **Draws at supplies of their own have different keys** (`plan-apart`).
- **A program that reads them to their end has this price** (`prices-add-up`).
- **The generated observer of a pair is such a program** (`pair-is-drawn`, `pair-price`). If its two numbers have keys in common, the bill is still enough (`pair-enough`).

## 3. The cases of the brief

In `Controls`, checked by Agda. Three draws have 2, 1 and 2 places:

| Case | Bill | Least fuel | Open keys |
| --- | --- | --- | --- |
| Nothing decided | 5 | 5 | 5 |
| **First value of the first draw selected:** its suffix can't be reached | 3 | 3 | 4 |
| Decided to go on in the first draw | 4 | 4 | 4 |
| Both, in different draws, in either order | 2 | 2 | 3 |
| **Unused draw:** `wider` with x, y and an unread w | 3 | 3 | 5 with w |
| **The same draw twice** | 4 | **2** | 4 |
| The same, after its first value was selected | 0 | 0 | 2 |
| **A guard that wants the largest first value** | 3 | **2** | 3 |
| The same guard, after that value was selected | 1 | 1 | 2 |
| A guard that stops after 0, draws with 2 and 1 places | 3 | 3 | 3 |

The last line surprised me. The guard stops the path that goes on everywhere, and the bill is still exact, because the path to the value 1 pays as much. A premise about that one path alone would be too strong.

Three refused files claim that the bill is the least fuel, for the draw that is read twice, for the guard, and with the unused draw. Each has an accepted neighbour.

## 4. What was checked

**236,811 replies of the compiled program** agree with an account in Python that walks every path.

- 3,837 sequences of one to three draws with decisions, three shapes of keys and four guards, each with the bill, the open keys, the hidden keys, the least fuel, and one search with the bill as fuel.
- 6,591 whole queries `wider`, with three targets. The bill of x and y is the least fuel in all of them. With the unused draw it is higher in 2,535.
- Eleven malformed requests are refused.

| Keys | Guard | Bill higher than the least fuel, of 3,837 | By at most | Open keys higher |
| --- | --- | --- | --- | --- |
| **All different** | **None** | **0** | 0 | 1,053 |
| | Only 0 goes on | 1,290 | 4 | 1,992 |
| | 0 doesn't go on | 537 | 4 | 1,541 |
| | Largest first value | 849 | 4 | 1,817 |
| Those of the first draw | None | 425 | 4 | 843 |
| One place later | None | 324 | 2 | 1,065 |

For different keys the script also computes `Reaches` in its own way. It agrees with "the bill is the least fuel" in all 15,348 cases.

## 5. Work and time

Three draws with 12 places each. What is looked at, as GHC counts it, and median milliseconds of seven interleaved rounds after a warm-up, with about 4 ms for the start of the program:

| Decisions | Bill | Places; ms | One search with that fuel, nodes; ms | Searches from 0 on, nodes; ms |
| --- | --- | --- | --- | --- |
| None | 36 | 39; 4.4 | 4,393; 7.2 | 71,280; 37.5 |
| First value of the first draw | 24 | 27; 4.3 | 338; 4.1 | 4,106; 5.5 |
| Values in the middle | 18 | 21; 4.0 | 742; 4.2 | 6,097; 6.2 |
| Each went on 6 times | 18 | 39; 4.1 | 1,027; 4.9 | 9,829; 12.3 |

The bill looks at each place once at most, and not behind a selected value. Its time doesn't show beside the start of the program. The ordinary searches grow with the product of the draws. Live memory is at most 0.53 MB. [`measured.txt`](../../agda/ca29t/measured.txt) has the ranges and allocations, and [`raw.csv`](../../agda/ca29t/raw.csv) every sample.

## 6. Limits

- **Draws in a fixed order, each `upTo n` with n known.** A second draw whose range depends on the first value isn't covered.
- **"Forced in full" is a premise about the program,** and nothing here checks it for a query. For `wider` it is only compared with the compiled program: its test reads x and y to their end whatever is due (CA27B).
- **Shared keys:** the bill is then enough, and not claimed to be needed. No exact price for them is given.
- **This isn't step CA29S.** That one asks for a certificate that is sufficient for a whole query. Here it is an exact price, for programs of one form.

## 7. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca29t/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca29t/run.py check'`: about six minutes, nearly all of it for compiling. `run.py measure 7 <raw.csv>` takes as long, and `run.py table agda/ca29t/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base 49c4b2cda1e87a60350721feee195a0e01d9600d`: passed.
- `CLEAP_AGDA_BASE=49c4b2cda1e87a60350721feee195a0e01d9600d agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else of mine running.
