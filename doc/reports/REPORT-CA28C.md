# Report: step CA28C (when an earlier decision hides a key)

27 December 2026 · Claude for Timothy Barbour · Brief [CA28C](https://github.com/trbarbour/cleap/pull/1033) · Builds on [CA27B](REPORT-CA27B.md), [CA22L](REPORT-CA22L.md) and [CA20F](REPORT-CA20F.md) · Trace [`doc/trace/CA28C.md`](../trace/CA28C.md) · Base `2fef0e49` · Sources [`agda/clients/CA28C/`](../../agda/clients/CA28C), [`agda/test/refused/CA28C/`](../../agda/test/refused/CA28C), [`agda/ca28c/`](../../agda/ca28c)

## 1. Answer

**In one `upTo` draw, a decision for a value hides every key after it.** A certificate names the decision, the hidden key and their places. It is proved that no continuation of the decisions asks for the key. An open key without a certificate is asked for by some continuation, so the certificate misses nothing.

**What the worst path has still to pay is exact:** the places before the first selected value, less those that a decision has skipped. An ordinary search of the draw ends exactly if it has that much fuel. This holds for every length of draw and any decisions, in any order.

**Counting all open keys is too high by exactly the number of hidden ones.** CA20F's price counts so. After the first value of `upTo 200` was selected it counts 199, and nothing is left to pay.

All of this is about one draw. Another draw may read the same key, and then a path does ask for it. No adoption is proposed.

## 2. The draw

`upTo n` is a row of n choices. Each offers a value, or goes on to the next.

| Decision at a place | What it does to the price | What it hides |
| --- | --- | --- |
| None | One key to pay, if no value is selected before it | Nothing |
| To go on | Nothing to pay at this place | Nothing |
| For the value | Nothing to pay here or behind it | Every open key behind it |

Which decision was made first doesn't matter. Only the places do.

## 3. What is proved

For `upToᴸ s (numᴸ n)`, which is what the generator makes, for all n, supplies s and decisions δ:

| Statement | Name in `Draw` |
| --- | --- |
| **No continuation asks for a key with a certificate** | `hidden-key` |
| Deciding the hidden key either way leaves the whole outcome of an ordinary search the same, at every fuel | `hidden-no-effect` |
| **Each open key has a certificate, or the path that goes on asks for it** | `each-open-key` |
| **An ordinary search with fuel m ends exactly if the remaining price is at most m** | `exact-price` |
| No continuation pays more open keys, and one pays that many | `most-of-a-path` |
| **The count of open keys is the remaining price and the hidden keys together** | `count-too-high` |
| In a package of CA19F, a hidden key of a draw in the sum is on CA20F's list and open, so it is charged | `charged-by-CA20F` |

`Exact.from-positions` says that the skipped places and the remaining price add up to the place of the first selected value. `Exact.too-high` says that one certificate is enough for the count to be too high.

A continuation is any assignment of bits to keys that agrees with the decisions. The keys of the draw are different because each name is longer than the one before (`ladder-apart`).

## 4. Closed cases

`upTo 3` in `Controls`, computed by Agda:

| Decisions | Remaining price | Open keys | Least fuel of the search |
| --- | ---: | ---: | ---: |
| None | 3 | 3 | 3 |
| Value at the first place | **0** | 2 | 0 |
| Value at the second | **1** | 2 | 1 |
| Value at the third | 2 | 2 | 2 |
| Go on at the first | 2 | 2 | 2 |
| Go on at the first, value at the second, in either order | **0** | 1 | 0 |
| Value at the second, go on at the third | 1 | 1 | 1 |

**Outside the claim.** With the value selected at the first place, `asked-elsewhere` has a second number that reads the hidden key. That search is cut without fuel. In `change 4 2 1` the first draw is finished, CA20F's price is 2, and the search needs 1, which is for the other draw (`in-a-query`).

Three refused files, each with an accepted neighbour:

- `GoingOnHides` makes a certificate from a decision to go on.
- `OpenIsCharged` claims that the count of open keys is the remaining price after a value was selected.
- `OtherDraw` claims the draw's price for a pair that reads the hidden key again.

## 5. What was checked

**32,904 replies of the compiled program** agree with an account in Python that lists every continuation and its path. It takes nothing from the rule above.

- All 1,093 rows of decisions for up to 6 places, each made in two orders. The account covers prices, places, the certificate for each key, the least fuel, and the answers and status at each fuel.
- 1,200 requests about whole queries with CA20F's price. It is higher than the least fuel in 24 of 120 cases.
- Nine malformed requests are refused.

| Places | Rows of decisions | Count of open keys too high | By at most |
| ---: | ---: | ---: | ---: |
| 2 | 9 | 1 | 1 |
| 3 | 27 | 7 | 2 |
| 4 | 81 | 33 | 3 |
| 5 | 243 | 131 | 4 |
| 6 | 729 | 473 | 5 |

## 6. Work and time

A draw with 200 places. Each cell has the price, what GHC counted, and the median milliseconds of seven interleaved rounds after a warm-up. About 5 ms of each is the start of the program.

| Decisions | Remaining price, by places | Count of open keys, by keys | Ordinary searches with fuel 0, 1, 2 and so on, by nodes |
| --- | --- | --- | --- |
| None | 200; 201; 4.7 | 200; 201; 5.5 | 200; 40,000; 735.7 |
| First value selected | **0**; 1; 5.2 | 199; 201; 5.5 | 0; 2; 5.1 |
| A value at place 101 | **100**; 101; 5.2 | 199; 201; 5.7 | 100; 10,202; 65.8 |
| Went on 100 times, value at place 151 | **50**; 151; 11.6 | 99; 201; 15.2 | 50; 7,702; 221.4 |

The remaining price looks at no place behind the first selected value, so it never looks at more than the count does. The times of these two are too close to the start of the program to tell them apart, except in the last row, where the ranges don't overlap. Live memory is under 0.6 MB everywhere.

[`measured.txt`](../../agda/ca28c/measured.txt) has the ranges and allocations, and [`raw.csv`](../../agda/ca28c/raw.csv) every sample.

## 7. Limits

- **One independent `upTo` draw of a numeral.** For a draw that depends on another, or another shape of choices, nothing is said.
- **No price for a whole query.** The prices of several draws aren't added here, and the test around them isn't treated.
- **It won't make CA20F know more searches as a whole.** CA22L shows that the test at the root decides for all skipped subtrees. For chains of such draws CA27B shows that CA20F's evidence of the sum's keys already knows every search that ends. The exact price is of use only to someone who asks after decisions have been made.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca28c/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca28c/run.py check'`: about six minutes, nearly all of it for compiling. `run.py measure 7 <raw.csv>` takes as long, and `run.py table agda/ca28c/raw.csv` prints the recorded times. I recorded both files with the functions of `run.py` on two builds that I had kept, after checking that their sources were the ones here.
- `python3 agda/caf3/gate.py inventory --base 2fef0e49f5874ddb9bf8e7a7e4bcc3acf1291b34`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else running.
