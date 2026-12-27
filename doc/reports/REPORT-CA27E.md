# Report: step CA27E (extend a partial result to full rows)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA27.md` (PR 1016), CA27E · Trace [`doc/trace/CA27E.md`](../trace/CA27E.md) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Sources [`agda/clients/CA27E/`](../../agda/clients/CA27E), [`agda/test/refused/CA27E/`](../../agda/test/refused/CA27E), [`agda/ca27e/`](../../agda/ca27e)

## 1. Answer

**An attainable tuple and one Boolean for each hidden free class are the same thing as a full row that satisfies the conditions.** `extension` goes one way and `choices` the other. Both inverse laws are proved, for all conditions and all selections.

A free class is a name that the conditions leave open. It is **hidden** if no selected coordinate depends on it. CA24K counts the others.

| Number | Value |
| --- | --- |
| Different tuples | 2^c, with c classes seen (CA24K) |
| Rows for each tuple | **2^h, with h classes hidden: the same for every tuple** |
| All satisfying rows | 2^(c + h) |

**One extension tells whether a tuple is attainable at all.** It is always a satisfying row, and it shows the tuple exactly if some row does. No tuple and no row is listed for that.

**Fair hidden bits give each row of a tuple the same chance.** That is right for weighted rows only if all rows of the tuple weigh the same. Section 4 has the smallest failures.

## 2. How it works

The names are gone through once, from the newest to the oldest, in the store that CA13H makes from the conditions.

| The name is | Its bit comes from |
| --- | --- |
| Defined by the store | Its form of an older name or a bit, with its sign |
| Free, and a coordinate depends on it | That coordinate of the tuple, turned if the form is negated |
| Free and hidden | The caller |

| Module | Content |
| --- | --- |
| `Extend` | The part that runs: `extension`, `choices`, `hidden`, `rows-with` for the caller's conditions. No proof |
| `Exact` | The theorems |
| `Controls` | Closed cases, and what goes wrong |
| `Program` | What the compiled comparison prints. Not in the verified core |

## 3. What is proved

For all conditions with a store, all selections s, tuples v and hidden bits c:

| Statement | Name |
| --- | --- |
| An extension satisfies the conditions, for any v | `full-row` |
| It shows v, if v is attainable | `shows-tuple` |
| **Its hidden bits are c again** | `bits-back` |
| **Each satisfying row is the extension of its own tuple by its own hidden bits** | `row-back` |
| Different hidden bits are different rows | `different` |
| **For an attainable v the list `extensions` has exactly the satisfying rows that show v** | `extensions-exact` |
| It has 2^h entries | `extensions-size` |
| The store has 2^(c + h) rows: each free class is counted once, as seen or as hidden | `all-rows` |
| An extension shows v exactly if some row does | `shown-test` |
| If all rows of v weigh k, then v weighs k·2^h | `equal-weights` |

`full-row` and `bits-back` need no premise on v. If the conditions contradict each other, there is no store: `hidden-classes` says `nothing`, and `rows-with` is empty. `conflicting` shows that for closed cases; in general it is CA13H's `solve-exact`.

The order of `extensions` is that of the hidden bits, `false` first and the newest name last. No search, fuel or status is in this package. It is about CA24K's block alone.

## 4. Controls

Three names a, b and c, of which c is the newest.

| Case | Conditions | Selected | Tuple | Rows, written a b c |
| --- | --- | --- | --- | --- |
| Negative sign | a ≠ b | b | 1 | 010, 011 |
| Two signs | a ≠ b, b ≠ c | a, c | 1, 1 | 101 |
| Repeated selection | None | b, b | 1, 1 | 010, 011, 110, 111 |
| The same, two bits for one name | None | b, b | 1, 0 | None: the extension shows 0, 0 |
| Nothing selected | a = b | None | Empty | 000, 001, 110, 111 |
| Conflicting literals | a is 1, a is 0 | b | 1 | None |

**The two numbers apart** (`two-numbers`), as exponents: for no condition, a alone has 2^1 tuples with 2^2 rows each. For a and c with a = b it is 2^2 tuples with one row each.

**Weights,** with only a selected and no condition, so that each tuple has four rows:

| Weight of a row | Tuple 0 | Tuple 1 | Rows of one tuple | Fair hidden bits are |
| --- | ---: | ---: | --- | --- |
| Always 5 | 20 | 20 | Equal | Right |
| 3 if c, else 1 | 8 | 8 | **Not equal** | **Wrong**: a row with c should come three times as often |
| 3 if a, else 1 | 4 | 12 | Equal | Right inside a tuple; the tuples themselves can't be drawn evenly |

So the counts 2^c and 2^h are enough to draw a row evenly, and they aren't enough for a weight that depends on the row. `by-hidden-unfair` proves the second line, for each of the two tuples.

| Wrong account | Refused file |
| --- | --- |
| One name shows two bits | `ImpossibleTuple` |
| A negated name is copied | `SignForgotten` |
| The number of tuples is the number of rows of one tuple | `TuplesForRows`: 4, not 2 |
| Fair bits are right for a weight on a hidden name | `WeightsIgnored`: 3, not 1 |

Each has an accepted twin beside it. I also put six faults into copies of `Extend`: a sign not read, a tuple not turned, a hidden bit fixed, a form copied without its sign, the hidden names counted when they are seen, and a hidden bit read as false. Agda refuses the modules for each.

## 5. Compiled

[`agda/ca27e/run.py`](../../agda/ca27e/run.py) compares the program with an account in Python that goes through every row and knows no store. **5,000 requests agree** in both exponents, in the extensions with their order, in whether a row shows the tuple, in how many do, and in that every satisfying row comes back. There are up to seven names, five conditions and four coordinates. In 2,976 a row shows the tuple, and in 1,812 of these a name is hidden. In 512 no row shows it, in 1,512 the conditions contradict each other, 1,659 select a name twice, and 2,584 have a condition that two names differ. A program that forgets the signs gives other rows in 1,071, so the comparison would notice it.

**All rows of one tuple,** by its extensions, or by going through all rows of the store and comparing. Milliseconds for five equal requests in one new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 4.13 (3.98 to 4.32).

| Names | Rows of the tuple, of all | Extensions | All rows |
| --- | --- | ---: | ---: |
| 16 free, 8 selected | 256 of 65,536 | **14.03** (13.89 to 14.49) | 66.22 (63.80 to 69.45) |
| 16 free, all selected | 1 of 65,536 | **4.65** (4.21 to 5.76) | 71.69 (68.60 to 75.49) |
| 16, opposite in pairs, 4 selected | 16 of 256 | 5.06 (4.79 to 6.97) | 5.01 (4.73 to 6.96) |
| 16 free, none selected | 65,536 of 65,536 | 191.46 (189.18 to 207.43) | **16.17** (15.65 to 16.96) |

**The last line is a loss.** Each extension starts from the first name again, while the list of all rows shares the older names. By GHC's counts 1,048,576 names are gone through for the 65,536 rows, against 65,535 steps that add a name to a shared row. So for all rows of a tuple the extensions are the better way only if the tuple keeps out most rows.

**One extension of a large block,** half of the names selected, no condition:

| Names | Rows of the tuple | One extension | The two numbers alone | Coordinates rewritten |
| ---: | --- | ---: | ---: | ---: |
| 64 | 2^32 | 6.77 (6.59 to 9.84) | 6.74 (6.49 to 6.88) | 4,032 |
| 128 | 2^64 | 10.88 (10.25 to 11.58) | 11.35 (10.99 to 12.72) | 16,256 |
| 256 | 2^128 | 36.86 (35.98 to 39.67) | 39.34 (37.59 to 46.70) | 65,280 |

The work is at most the number of names times the number of coordinates, as for CA24K's count. That is read from the definitions and from the entries, and isn't a theorem here.

**Memory.** For the 16 free names the extensions allocate 40 MB against 165 MB with 8 selected, and 1,020 MB against 97 MB with none. The most live data that a collection saw is under 0.1 MB in all cases with 16 names, and 1.7 MB for 256 names. This is what GHC reports with `-t`, and it depends on when a collection runs.

All rows are in `times.txt`, all rounds in `raw.csv`. Four processors. My other checks were stopped during the run. The load of 1.57 that is recorded is the average of the minute before.

## 6. Limits

- One block, and Boolean names with the conditions of CA13H's language: a bit, equal, different. A form there has one name at most, and the proof uses that.
- A row is the whole valuation. What a client does with it, its price and its weight aren't part of it.
- For weights that differ inside a tuple this package only shows the failure. It has no weighted draw.
- Whether prefixes of a search have fibres of equal size is CA26T's question. Nothing of it is used here.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=d4b040b4e08da41f331411834f5893cb8300a5ec agda/scripts/check.sh` | Passed. The parts were run separately on one machine, side by side with other checks |
| `agda/caf2/run.sh roots $(cat agda/ca27e/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca27e/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the entries. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
