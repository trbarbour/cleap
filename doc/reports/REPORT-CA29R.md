# Report: step CA29R (searching the first lost budget from below)

27 December 2026 · Claude for Timothy Barbour · Brief [CA29R](../TASK-AGDA-CA29.md) (PR 1148) · Builds on [CA28B](REPORT-CA28B.md) and [CA27C](REPORT-CA27C.md) · Trace [`doc/trace/CA29R.md`](../trace/CA29R.md) · Base `49c4b2cd` · Sources [`agda/clients/CA29R/`](../../agda/clients/CA29R), [`agda/test/refused/CA29R/`](../../agda/test/refused/CA29R), [`agda/ca29r/`](../../agda/ca29r)

## 1. Answer

**Searching from below removes the bad case of halving, and costs some time where nothing is lost.** The search tries the budgets 1, 2, 4 and so on, up to the limit, until the status is lost. Then it halves between the last budget that knows and the first that doesn't.

- **It gives the answer of asking one budget after the other,** or says with it that no budget loses the status. This is proved for every query, fuel, list of keys and evidence.
- **No budget is tried twice, and with a loss at j only budgets below 2 j are tried.** Both are proved.
- **Lost at budget 1:** 29 ms, against 228 for halving and 45 for one after the other.
- **Never lost:** 20 to 36 ms, against 9 to 11 for halving, which asks for the limit first.
- **Lost at about half of the limit:** the same as halving, within the spread.

So halving is better if a query probably keeps its status, and searching from below if it may lose it early. Searching from below was at most about 3.5 times slower than the best of the ways in these cases, and halving almost eight times. I propose no adoption.

## 2. The search

`double knows limit` gets only the function `knows` and a limit, as CA28B's searches do.

1. If the limit is 0, the answer is "never", and nothing is tried.
2. It tries 1, 2, 4 and so on. Instead of the first one that isn't below the limit, it tries the limit.
3. If budget `high` loses the status and `low` was the last that knows it, CA28B's `halve` runs on what is known `k` budgets after `low`. This function is false from `high` on without asking, so the cached end isn't tried again. Budget 0 is never tried, because it always knows.

| Statement | Name |
| --- | --- |
| **`double` is right for all budgets,** given that nothing changes above the limit, what is lost stays lost, and 0 knows | `Search.double-right` |
| **It is equal to the linear scan** | `Search.same-as-scan` |
| No budget is tried twice, for any `knows` | `Search.tried-distinct` |
| Each is from 1 to the limit | `Search.tried-within` |
| **With a loss at j, each is below 2 j** | `Search.tried-small` |
| Between two ends at most as many as there are doublings from 1 to their distance | `Search.between-count` |
| **For a query it is the answer of all of CA28B's ways,** with both limits and all three lists of keys | `Right.same-first-loss` |
| It is about the budgets of `CA19F.Client` | `Right.client-doubled` |

The premises are CA28B's proofs, which rest on CA27C.

With a loss at j it tries at most 2 ⌈log₂ j⌉ budgets, and 1 for j = 1. The script checks this number for each request. It is not a theorem, only its two parts above are.

## 3. The cases of the brief

In `Controls`, checked by Agda:

| Limit | First loss | Budgets that are tried |
| --- | --- | --- |
| 40 | 1 | 1 |
| 40 | 13 | 1, 2, 4, 8, 16, 12, 14, 13 |
| 40 | 39 | 1, 2, 4, 8, 16, 32, 40, 36, 38, 39 |
| 40 | never | 1, 2, 4, 8, 16, 32, 40 |
| **0** | never | none |

- **A bound of 0 occurs.** With no fuel nothing is announced, so the longest announcement is 0. The limit from the heights is always at least 2.
- **The premise is needed.** For something that is lost at 3 and known again at 4 the search says "never", and asking one after the other says 3.

Three refused files, each with an accepted neighbour: `ComesBack` leaves the premise out, `LowLimit` takes the limit 0 for a query that announces one constraint, and `PastTheLimit` claims that the next power of two is tried and not the limit.

## 4. Work

Budgets that are tried, and calls of the pruned search as GHC counts them, with CA19F's keys and evidence:

| Query | First loss | Limits | One by one | Halving | From below | From below, longest announcement |
| --- | --- | --- | --- | --- | --- | --- |
| Early: large | 1 | 20, 80 | 2; 17,378 | 8; 14,728 | **1; 4,742** | 1; 4,742 |
| Early: 100 choices, more fuel | 5 | 101, 102 | 6; 888 | 8; 459 | 6; 738 | 6; 738 |
| Late: 100 choices | 52 | 101, 102 | 53; 462 | **8; 49** | 12; 94 | 12; 94 |
| Absent: large | never | 10, 40 | 41; 18,086 | **1; 379** | 7; 3,295 | 5; 2,537 |
| Absent: repeated keys | never | 20, 60 | 61; 20,145 | **1; 317** | 7; 2,591 | 6; 2,274 |
| At the limit | 1 | 1, 2 | 2; 13 | 2; 12 | 1; 6 | 1; 6 |
| Nothing announced | never | 0, 60 | 61; 122 | 1; 2 | 7; 14 | **0; 0** |

The other two lists of keys give the same numbers, but for "late", where the sum's list loses at 51, and one or two calls. [`recorded.txt`](../../agda/ca29r/recorded.txt) has all of them. The solver's keys are gathered at most once for a request.

"Late" is the latest loss, compared with its limit, that I found among large queries.

## 5. Time and memory

Seven interleaved rounds after a warm-up. Median milliseconds and allocated megabytes, with about 5 ms for the start of the program:

| Query | Keys | One by one | Halving | From below |
| --- | --- | --- | --- | --- |
| Early: large | All draws | 44.8; 65.5 | 228.0; 841.0 | **29.3**; 60.0 |
| | Sum | 35.8; 43.1 | 158.3; 490.5 | **29.1**; 37.6 |
| | Sum, one in front | 37.9; 43.1 | 159.4; 490.5 | 33.0; 37.6 |
| Early: 100 choices, more fuel | All draws | 28.6; 22.9 | 49.6; 47.5 | 32.2; 32.1 |
| | Sum | 27.9; 22.0 | 49.5; 44.8 | 39.6; 30.8 |
| | Sum, one in front | 30.8; 22.0 | 50.1; 45.0 | 33.9; 30.9 |
| Late: 100 choices | All draws | 108.0; 105.2 | 43.2; 29.8 | 39.6; 27.9 |
| | Sum | 108.6; 92.4 | 43.9; 27.1 | 39.3; 25.4 |
| | Sum, one in front | 109.5; 96.1 | 48.6; 27.2 | 44.0; 25.5 |
| Absent: large | All draws | 124.1; 414.2 | **10.4**; 10.5 | 35.5; 69.5 |
| | Sum | 89.3; 253.9 | **8.8**; 6.5 | 22.0; 42.9 |
| | Sum, one in front | 86.9; 253.9 | **9.2**; 6.5 | 21.9; 42.9 |
| Absent: repeated keys | All draws | 91.6; 291.0 | **11.0**; 5.4 | 19.9; 33.8 |
| | Sum | 123.2; 291.0 | **9.5**; 5.4 | 19.8; 33.9 |
| | Sum, one in front | 92.3; 291.2 | **11.0**; 5.6 | 23.8; 34.1 |

Bold marks a way whose range doesn't overlap with those of the other two.

- **Calls don't tell the time.** In the late case searching from below makes twice as many calls as halving and allocates a little less. In the early large case halving makes fewer calls than asking one by one and takes five times as long. A call costs more with a larger budget, and halving starts with the large ones.
- **The longest announcement as a limit doesn't pay for the time.** For the early large case it takes 139 ms instead of 29, because finding this limit goes through the ordinary search. For the absent cases the two are within the spread.
- **Memory** is the same for all ways, at most 2.3 MB live.

[`measured.txt`](../../agda/ca29r/measured.txt) has the ranges and all five ways, and [`raw.csv`](../../agda/ca29r/raw.csv) every sample.

## 6. What was checked

**190,836 replies of the compiled program** agree with an account in Python: 3,534 queries, three lists, three kinds of evidence, and six requests. One request prints the budgets that are tried, in their order. The account knows the status at every budget from CA28B's script. It works out the budgets from the first loss, without the search. Eight malformed requests are refused.

144 of the queries were added for later losses. In CA28B's no loss is above 3. In 135 of the 31,806 combinations the first loss is above 8.

## 7. Limits

- One query and one fuel, one list and one evidence, as in CA28B.
- That the compiled program tries exactly the listed budgets is counted for the cases of section 4, and not proved. Agda's equations don't say what is evaluated.
- The times are of seven queries. Which way is best depends on how often a status is lost early, and I have no sample of real queries.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca29r/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca29r/run.py check'`: about seven minutes, most of it for compiling. `run.py measure 7 <raw.csv>` takes about as long, and `run.py table agda/ca29r/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base 49c4b2cda1e87a60350721feee195a0e01d9600d`: passed.
- `CLEAP_AGDA_BASE=49c4b2cda1e87a60350721feee195a0e01d9600d agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else of mine running.
