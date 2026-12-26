# Report: step CA22L (one test for all skipped work)

26 December 2026 · Claude for Timothy Barbour · Brief [CA22L](../TASK-AGDA-CA22.md#ca22l) · Builds on [CA20F](REPORT-CA20F.md) · Trace [`doc/trace/CA22L.md`](../trace/CA22L.md) · Base `cf83846a` · Sources [`agda/clients/CA22L/`](../../agda/clients/CA22L), [`agda/test/refused/CA22L/`](../../agda/test/refused/CA22L), [`agda/ca22l/`](../../agda/ca22l)

## 1. Answer

**One comparison is enough for a whole search: is the fuel at least the number of counted keys?** CA20F asks this of every skipped subtree, by looking up each counted key among the decisions made there. All those questions have the same answer, and it is known before the search starts.

**The reason is short.** The search skips a subtree only before the end of the guard. Up to there every open choice is a counted key. So each choice takes one from the open keys and one from the fuel, and the comparison between them never changes.

**The whole quick observation is CA20F's**: answers, verdict and the reason of an unknown status, for each kind of evidence, every route and every offer. So is the settled outcome.

**With fuel for all draws the verdict needs no search at all.** This holds for the evidence `all-draws`, and only for a caller who doesn't read the answers.

**It halves the time where CA20F has to ask everywhere**: 24 ms instead of 54 for a search with 250 skipped subtrees and fuel for all. It gains nothing where CA20F stops at the first subtree. The search holds as much memory as before.

It is a study in the verified core. CA20F is unchanged, and nothing is adopted.

## 2. What is proved

| Statement | Name |
| --- | --- |
| Deciding an open key that is listed once takes one off the price | `Cost.price-listed` |
| Deciding a key that isn't listed takes nothing off | `price-other` |
| So the price along a path can be kept by a count, one decision after the other | `carried-right` |
| **At every skipped subtree the fuel covers the price exactly if it does at the root** | `Level.all-say`, for any list that has each key once and every key of the sum |
| So it is for each kind of evidence | `Right.all-alike` |
| **The same quick observation as CA20F, reasons included** | `same-quick`, `same-ask` |
| The same settled outcome | `same-whole`, `same-outcome` |
| **The verdict without a report, where all draws have fuel** | `same-early` |
| So answers, verdict and outcome are right for the reference | `answers-once`, `verdict-once`, `outcome-once` |

**What this says about settling.** Either no skipped subtree has to be searched by the reference, or each one is. Evidence never settles a part of them.

**The incremental price is there, and isn't needed.** The brief asks for it, and `carried-price` computes it. Kept in the search, it would be a number in every node, for a test whose result can't change.

## 3. Two rules that are wrong

- **The sum alone** (`Controls.sum-alone`): "the fuel covers the sum's keys, so the status is `exhausted`". `carried 2 3 2 1` at fuel 3 is cut behind the guard, where its answer opens a draw that the sum doesn't read. The one test speaks only of what was skipped. The status of the walked part comes first. Agda refuses `SumAlone`, and in the comparison the rule is wrong for 348 of 3,546 queries, all of them `carried`.
- **One test for a list with repeats.** `weighed-in 1 4` meets one key four times. At fuel 1, four is too much at the root, and at each skipped subtree nothing is open any more. So the tests do differ, and Agda refuses `RepeatedKeys`. The landed lists have each key once (`distinct-once`).

## 4. Counts

GHC's counters (`-fhpc`), with a process for each request, for the verdict alone. Budget 1,000,000. An account in Python predicts the steps along the lists and the reports, and the runner demands them. "Steps" are the entries of CA15E's `opens`, one for each counted key and one for the end of the list.

| Query `t u b c`; fuel | Evidence | Skipped | Keys | Steps: CA20F, one test | Decisions looked at | Reports, verdict early |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `wider 40 20 40 20`; 60 | the sum's | 250 | 60 | 15,250, **0** | 289,825, 19,038 | 1 |
| the same | all draws, unknown | 250 | 80 | 81, **0** | 19,275, 19,038 | 1 |
| the same; 80 | all draws | 250 | 80 | 20,250, **0** | 404,405, 19,038 | **0** |
| `wider 81 20 40 20`; 60, refuted at the root | the sum's | 1 | 60 | 61, **0** | 60, 0 | 1 |
| `carried 40 20 40 20`; 80 | the sum's | 250 | 60 | 15,250, **0** | 305,885, 35,098 | 1 |
| the same; 60, cut | the sum's | 250 | 60 | 0, 0 | 35,098, 35,098 | 1 |
| `weighed-in`, `b` 40, `t` 83; 40 | either | 40 | 40 | 1,640, **0** | 37,135, 14,044 | 0 for all draws |

- **What remains is the search's own work.** The 19,038 decisions are looked at by the search at its choices, with any evidence.
- **CA20F is cheap where it fails**, because it stops at the first skipped subtree without fuel. It is expensive where the verdict is `exhausted`.
- **One report is made** by either version on the hinted route, for the verdict, the answers or both, in either order. The control `t` makes two, and the runner demands that.
- **What is read of the skipped subtrees** is whether there is one. CA20F keeps their decisions until they are counted.

## 5. Times

An Intel Xeon at 2.30 GHz, nothing else running, normal optimisation, one warm-up and seven interleaved rounds. Each output was compared, and no run was stopped. The numbers are median milliseconds, with the range, for the whole process, about 4 ms of it being the start. All are for the verdict alone.

| Query | Evidence | CA20F | One test | Verdict early |
| --- | --- | ---: | ---: | ---: |
| `wider`, fuel for all | all draws | 54 (53 to 78) | **24** (22 to 29) | **4.0** (3.9 to 5.5) |
| `wider`, fuel for the sum's keys | the sum's | 45 (43 to 55) | **22** (22 to 28) | 23 (22 to 28) |
| the same | all draws | 23 (21 to 32) | 27 (21 to 29) | 24 (22 to 29) |
| `wider`, 200 unused draws | all draws | 36 (34 to 48) | 45 (35 to 50) | **51** (48 to 64) |
| `wider`, refuted at the root | either | 4 | 4 | 4 to 5 |
| `carried`, fuel for all | all draws | 74 (69 to 99) | **39** (38 to 40) | **4.0** (3.9 to 5.4) |
| `carried`, cut | either | 39, 40 | 39, 39 | 39, 39 |
| Repeated keys | all draws | 26 (25 to 27) | 24 (23 to 25) | **9.4** (8.5 to 11.6) |

- **One test isn't slower anywhere beyond the spread.** The 45 in the fourth row isn't a loss: its range covers CA20F's, and with the answers asked for too the medians are 36 and 36.
- **The early verdict has a price when it fails**: 51 ms instead of 36 with 200 unused draws. It counts all draws first, and then the ordinary verdict counts them again. That is my reading of the program, not a separate measurement.
- **Retained state.** The largest live memory, found by a frequent collector in one run of its own, is 1.7 to 1.9 MB with either version. It belongs to the search and its report. The early verdict holds 0.07 MB, as there is no search.
- **Without a package**, on the ordinary route, answers and verdict together take 66 ms instead of 242, with 0.1 MB live instead of 98. This isn't due to the one test. CA20F makes the ordinary search twice there, and the new version once, as [CA21K](https://github.com/trbarbour/cleap/pull/752) found for CA19F.

## 6. What was checked

- **Outputs before counts.** 8,640 queries, 345,600 requests: `wider`, `carried`, `weighed-in`, and `area` for the ordinary route, with three kinds of evidence, both versions, the early verdict and two controls. They agree with CA18B's account in Python, which has its own search and solver.
- **That account tests every skipped subtree by itself**, and compares with the one test. They agree for all queries, so the theorem has a check that doesn't use Agda.
- **Two refused files**, each with an accepted twin.

## 7. Limits

- **CA19F's programs only**: draws, then one test of a known target against a sum. The proof needs that nothing is skipped behind the guard, and that every choice before it is in the list.
- **The search must cost one unit of fuel for each open key**, as the runtime does.
- **The early verdict helps only for `all-draws`.** To count all draws takes more comparisons than to count the sum's keys, if a draw is unused.
- **The counts belong to this Agda and this GHC.**

## 8. Recommendation

1. **When CA20F's evidence is adopted, use the one test.** It is a shorter program, and `Judge` needs no price of a subtree.
2. **Keep the walked part's status first.** Without it the rule is the wrong one of section 3.
3. **Offer the early verdict to callers who ask for the status alone.** Hand the counted keys on, so that a failed early test costs nothing twice.

These are inputs for the next design round. No decision of Tim's is needed for this step to land.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca22l/run.py check'`, about four minutes.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca22l/run.py measure 7 <raw.csv>'`, on an idle machine. The samples are in `agda/ca22l/raw.csv`, the summary in `measured.txt`.
- `agda/caf2/run.sh roots $(cat agda/ca22l/roots.txt)`: exit 0.
- `python3 agda/caf3/gate.py inventory --base cf83846a`: passed.
- `agda/scripts/check.sh`, all eight parts, runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Trusted: Agda, GHC, its counters, and the runner's account in Python.
