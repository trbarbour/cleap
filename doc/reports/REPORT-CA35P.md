# Report: step CA35P (a given amount is left out of the search for keys)

30 December 2026 · Claude for Timothy Barbour · Brief CA35P in [`doc/TASK-AGDA-CA35.md`](https://github.com/trbarbour/cleap/pull/1507) (PR 1507) · Builds on [CA34P](REPORT-CA34P.md) and [CA24P](REPORT-CA24P.md) · Trace [`doc/trace/CA35P.md`](../trace/CA35P.md) · Base `7e6261fa` · Sources [`agda/clients/CA35P/`](../../agda/clients/CA35P), [`agda/test/refused/CA35P/`](../../agda/test/refused/CA35P), [`agda/ca35p/`](../../agda/ca35p)

## 1. Answer

**In a private copy the installed client now answers in 5 ms for an amount due of 10^9.** The installed one takes 2.6 s for 10^7, and 0.49 s if it only keeps the number as in CA34P.

**Everything it says is proved to be the same,** for every offer, supply, environment, budget and fuel: the list of keys in the same order, the answers, what is told of the status at once, and the settled outcome.

**The reason is small.** A number without a choice has no keys, so looking for them there finds nothing. The caller already gives the number with its proof, and the gathering leaves out that one argument.

**A computed amount takes the installed way, unchanged.** So does a query without a package.

**Large bounds of draws are a different matter.** With 3 due and a draw up to 1,600 the client takes 105 ms, with or without this step.

## 2. What is new

[`Skip`](../../agda/clients/CA35P/Skip.agda) has the gathering without one argument, and CA19F.Client's `ask-quick` and `ask` with one argument more: `number` with CA34P's proof, or `computed`.

| Statement in [`Right`](../../agda/clients/CA35P/Right.agda) | Name |
| --- | --- |
| **`numᴸ n` has no keys,** for every `n` | `numeral-has-none` |
| Any argument without keys can be left out, and the list stays the same | `nothing-lost` |
| The draws of a query don't change the amount, wherever it stands at the test | `still-there` |
| **The gathered list is the installed one,** and the one that CA19F defines | `same-list`, `same-as-defined` |
| **What the client says at once and its settled outcome are CA19F.Client's** | `same-quick`, `same-outcome` |
| So they are right for the ordinary search, which starts without decisions | `answers-right`, `told-right`, `outcome-right` |

## 3. Controls

- **Closed cases in Agda:** 10^9 due with fuel for two, one and no draw; all amounts that two draws can pay, and one unit more; nothing due; what is told at once; a query without a package; an amount that is worked out in the source language; an amount of 1 or 3.
- **Leaving out the wrong thing loses a key.** The amount "1 or 3" has one, and the shorter gathering doesn't find it. That is why the proof is asked for.
- **Two refused files,** each with an accepted neighbour: a draw left out instead of the amount, and "1 or 3" handed over as the number 1.
- **49,012 requests** agree with the account in Python of CA30Q and CA32Q. 6,804 go to each of seven ways: this step's client settled and at once, with a number and with a computed amount, and three landed ones. Nothing is due in 1,264 of the 6,804, 324 have no package, and in 890 the status isn't known at once.
- **2,025 requests with an amount that isn't given as a number,** worked out or a choice, agree with the ordinary search.
- **Amounts of 0, 4, 5, 9, 1,000, 10^9 and its neighbours, and 10^30.** The draws can't pay more than 4, so each from 5 on has the reply of 9.

## 4. Compiled

The query is CA30B's `both-after` with two draws up to 4. Medians in milliseconds of seven rounds in mixed order after a warm-up, for a whole process. A process without a request takes 4.9.

| | Entered more often for a larger amount | 0 | 10^6 | 10^7 | 10^9 |
| --- | --- | ---: | ---: | ---: | ---: |
| CA19F's route alone | `numᴸ`, `numeral?`, `suc-of` | 4.5 | 125 | 1,105 | not run |
| CA34P's route alone | Nothing | 4.7 | 4.9 | 4.6 | 5.4 |
| Then the installed gathering | `numᴸ`, `keysᴺ` | 4.7 | 49 | 489 | not run |
| **Then this step's gathering** | Nothing | 5.3 | 4.8 | 4.5 | 5.0 |
| The installed client | `numᴸ`, `numeral?`, `suc-of`, `keysᴺ` | 5.0 | 232 | 2,561 | not run |
| The installed client with the number kept | `numᴸ`, `keysᴺ` | 5.1 | 48 | 495 | not run |
| **This step's client** | Nothing | 4.9 | 5.0 | 5.2 | **4.9** |
| The installed client, at once | As settled | 4.9 | 230 | 2,620 | not run |
| **This step's client, at once** | Nothing | 4.4 | 4.6 | 5.0 | **4.7** |
| The ordinary search | Nothing | 4.8 | 4.6 | 4.5 | 4.8 |

- **Memory:** for 10^5 the most live data is 7.4 MB for the installed client, 1.2 MB with the number kept, and 0.07 MB here. It is 0.07 MB for 10^9 too.
- **The draws are made once.** My first version wrote the point of the test in a `where`, and the compiled program made it twice, and all draws with it. The point is now an argument. For an amount of 3 no function that makes the draws is entered more often than in the installed client.
- **Usual questions cost the same.** In the 11 fresh cases of CA32Q's own times the medians differ by less than the ranges, and the allocation by at most 0.2 MB.

| 3 due, and the draw that the guard reads goes up to | 100 | 1,600 |
| --- | ---: | ---: |
| The installed client | 5.7 | 108 |
| The installed client with the number kept | 5.9 | 107 |
| This step's client | 5.7 | 105 |
| The ordinary search | 4.7 | 5.3 |

A draw up to 1,600 has that many keys, and the client gathers them and hands them to its solver. With a fuel of 5 the ordinary search looks at a few of them only.

## 5. If it is adopted

I changed no installed file. Whether the installed client gets this is a question for Tim. It would be an addition:

- `CA19F.Client` would get two functions, or an argument with the default `computed`. The present ones stay as they are.
- A caller who has the number writes `number (t , refl)`. For the ten questions of the earlier studies `refl` is accepted for all arguments (CA34P).
- **It helps only with amounts of about 10^5 and more.** Those are rare in our questions, since draws that small can't pay them.

## 6. Limits

- The landed ways that read the amount were stopped at 10^7. At 10^9 they would need minutes and tens of GB.
- That nothing is entered more often is counted for one query. That the replies are the same is proved for all.
- The other arguments are still searched for keys. A bound of 1,600 costs 1,600 units there, but its draw costs more anyway.
- The installed client takes no earlier decisions, and neither does this one.

[`recorded.txt`](../../agda/ca35p/recorded.txt) has the counts and comparisons, [`measured.txt`](../../agda/ca35p/measured.txt) all ranges, allocation and live data, and [`raw.csv`](../../agda/ca35p/raw.csv) every sample. No run was stopped by the limits of 300 s and 4 GB. Live data was measured apart, with `-A64k -G1`, so that every collection sees all of it.

## 7. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca35p/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca35p/run.py check'`: about four minutes, most of it for compiling. `run.py measure 7 <raw.csv>` takes about four, and `run.py table agda/ca35p/raw.csv` prints the recorded times. I measured with the functions of `run.py` on a build of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base 7e6261fac493e606c37f0c6597398a549b8a5fa4`: passed.
- `CLEAP_AGDA_BASE=7e6261fac493e606c37f0c6597398a549b8a5fa4 agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else of mine running.
