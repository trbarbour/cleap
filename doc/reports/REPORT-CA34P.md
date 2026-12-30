# Report: step CA34P (the amount due is kept as a number)

29 December 2026 · Claude for Timothy Barbour · Brief CA34P in [`doc/TASK-AGDA-CA34.md`](https://github.com/trbarbour/cleap/pull/1439) (PR 1439) · Builds on [CA33N](REPORT-CA33N.md) and [CA32Q](REPORT-CA32Q.md) · Trace [`doc/trace/CA34P.md`](../trace/CA34P.md) · Base `792233c3` · Sources [`agda/clients/CA34P/`](../../agda/clients/CA34P), [`agda/test/refused/CA34P/`](../../agda/test/refused/CA34P), [`agda/ca34p/`](../../agda/ca34p)

## 1. Answer

**With the number kept, CA32Q's client answers in 4 ms for an amount due of 10^9.** Before, it took 2.4 s for 10^7 already, and about 700 MB at that size if the memory grows as measured up to 10^5.

**The walk was only in the offer's route.** The caller has the amount as a number, writes it as a number of the source language, and the route reads all of it to have the number again. The guard and the solver never needed more than its first units.

**The caller now hands over the number with a proof that it is that amount.** For all ten questions of the earlier studies the proof is `refl`, whatever the arguments are. The outcome is proved to be the ordinary search's for every offer.

**The term in the source language still exists, and costs nothing.** It is made only as far as somebody looks: ten units of 10^9 in this query.

**The installed client isn't cured by this alone.** It also looks for keys in the amount, unit by unit. With the number kept it takes 0.44 s instead of 2.5 s for 10^7.

## 2. What is new

[`Target`](../../agda/clients/CA34P/Target.agda) defines for an offer and its arguments what the caller has to give: a number `n`, and a proof that the argument which the package names as its target is `numᴸ n`. An offer without a package needs nothing. `route-with` makes the route from it, and three landed clients run behind that route as they are.

| Statement | Name |
| --- | --- |
| **The route is the one that CA19F reads back** | `Right.same-route` |
| **CA32Q's client gives the ordinary search's outcome,** for every offer, budget, fuel, number of probes, credit, guide and earlier decisions | `Right.capped-with-right` |
| The same for settling at once (CA23Q) and for the installed client | `one-with-right`, `installed-with-right` |
| **The same for ten questions with any arguments,** where no proof is asked of the caller | `Questions.reply-right` |
| At most one number fits, and none if the target has a choice | `Right.one-target`, `no-target` |

The ten questions are the seven of CA30Q's desk, CA30B's two and CA32Q's `two-hidden`.

## 3. Where the number is walked through

The query is CA30B's `both-after` with two draws up to 4. The counts are GHC's, the times are medians in milliseconds of seven rounds in mixed order after a warm-up, for a whole process. A process without a request takes 4 to 5.

| Part | Entered more often for a larger amount | 10^6 | 10^7 | 10^9 |
| --- | --- | ---: | ---: | ---: |
| Construct the term, first constructor only | Nothing; `numᴸ` once | 4 | 4 | 4 |
| Construct and evaluate all of it | `numᴸ`, `numeral?`, `suc-of` | 148 | 1,802 | not run |
| **The route of CA19F's offer** | `numᴸ`, `numeral?`, `suc-of` | 105 | 985 | not run |
| **This step's route** | Nothing; `numᴸ` never | 4 | 4 | 4 |
| Behind it, the keys of the sum | Nothing | 4 | 4 | 4 |
| Behind it, the hunt through the guard | Nothing | 4 | 4 | 4 |
| Behind it, the solver's report | Nothing | 4 | 4 | 4 |
| Behind it, the keys of all arguments | `numᴸ`, `resolve`, `keysᴺ` | 48 | 553 | not run |

The parts are measured each up to its result, so they contain what comes before them.

**So constructing the term forces no walk, and evaluating it does.** The program makes it when it is looked at. The ordinary search looks at 15 units, the solver's way at 10. The guard compares the amount with what the draws can pay and stops at the smaller number.

| Client | 10^6 | 10^7 | 10^9 |
| --- | ---: | ---: | ---: |
| CA32Q's | 197 | 2,420 | not run |
| **CA32Q's with the number kept** | 4.0 | 3.9 | **3.9** |
| Settled at once (CA23Q) | 204 | 2,359 | not run |
| Settled at once with the number kept | 5.1 | 3.9 | 3.8 |
| The installed client | 208 | 2,492 | not run |
| The installed client with the number kept | 44 | 437 | not run |
| The ordinary search | 4 | 4 | 4 |

- **The old way needs memory too,** because reading back builds the whole number before it has the first unit of the result. For 10^5 the most live data is 7.4 MB, and 0.07 MB with the number kept. That is about 73 bytes for each unit.
- **For usual questions nothing changes.** In the 11 cases of CA32Q's own times the medians differ by at most 2.1 ms where they are below 100 ms, and by 19 of 551 ms in the longest one, some up and some down.

## 4. Controls

- **Closed cases in Agda:** 10^9 due, with three amounts of fuel; all amounts that two draws can pay, and one unit more; an offer without a package; a target that is 0 or 1, where no number is accepted.
- **Two refused files,** each with an accepted neighbour: 2 given for a target of 3, and the bound of a draw given for the target.
- **273,401 requests of CA32Q's check** agree with its account in Python: 108,234 for the new client, 41,706 of them after decisions, 127,151 for its hunt alone, and 9,504 each for the two other new clients and two landed ways.
- **120 routes of ten questions,** old and new, small amounts with and without a package.
- **Amounts of 5, 9, 1,000, 10^9 and its neighbours, and 10^30** with all ways that keep the number and with the ordinary search. The draws can't pay more than 4, so each has the reply of 9.

## 5. What it means

- **Whoever calls with a number should hand over the number.** This holds for each client behind CA19F's route.
- **It is an addition and no change.** The offers, the generator and the clients stay as they are, and a caller whose target is computed uses the old route.
- **For the installed client one would also have to leave the target out of the gathering of keys.** A numeral has none. That needs a proof about the gathered list, and I didn't look into it.

I propose no shared change in this step. Amounts far above what the draws can pay are rare in our questions.

## 6. Limits

- The query of the large amounts has small draws. A large bound of a draw is a large search, and nothing here changes that.
- The old clients weren't run at 10^9. By the figures up to 10^5 they would need about 70 GB there.
- The counts are for one query. That the route is the same for every offer is proved, but what each query demands of the amount isn't.
- Live data was measured in one run each with `-A64k -G1`, for 1,000 and 10^5.

[`recorded.txt`](../../agda/ca34p/recorded.txt) has the counts and comparisons, [`measured.txt`](../../agda/ca34p/measured.txt) all ranges, allocation and live data, and [`raw.csv`](../../agda/ca34p/raw.csv) every sample. No run was stopped by the limits of 300 s and 4 GB.

## 7. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca34p/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca34p/run.py check'`: about ten minutes, nearly all of it for compiling. `run.py measure 7 <raw.csv>` takes about as long, and `run.py table agda/ca34p/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base 792233c37b65f754441c27bf58c994f6867b4e09`: passed.
- `CLEAP_AGDA_BASE=792233c37b65f754441c27bf58c994f6867b4e09 agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else of mine running.
