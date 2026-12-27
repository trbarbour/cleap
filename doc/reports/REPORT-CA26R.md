# Report: step CA26R (an allowance and scoped records in the continuation client)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA26.md` (PR 975), CA26R · Trace [`doc/trace/CA26R.md`](../trace/CA26R.md) · Base `9bae6434adebca59ee41a5746efa68aa2b2c683a`, a `main` with CA25N, CA25O and CA25P (PRs 952, 971, 972) · Sources [`agda/clients/CA26R/`](../../agda/clients/CA26R), [`agda/test/refused/CA26R/`](../../agda/test/refused/CA26R), [`agda/ca26r/`](../../agda/ca26r)

## 1. Answer

**The three parts work together, and no result changes.** One client waits for an answer, inspects the trees within one allowance for all calls, and serves from scoped records. Each call gives the ordinary search's answers, in order, with its status, for every patience, allowance and rule. There is no premise (`calls-right`).

**But the inspection earns nothing once the records are scoped.** Without a common key all successes share one scoped record anyway, so there is nothing for it to find out. An allowance of zero is as fast as a full one, or faster. All answers, ms for one request:

| Trees | Search at each success | CA25P, no waiting | This step, always waits | Waits for 2 successes | Waits for 2, allowance 0 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `loose 40`, every success goes on | 226 | 54 | 57 | 58 | 51 |
| `loose 40`, only the last one goes on | 197 | 20 | **207** | 24 | 20 |
| `captured 40`, every success goes on | 166 | 52 | 55 | 52 | 54 |
| `captured 40`, no success goes on | 143 | 28 | **145** | 31 | 27 |
| `triangle 60`, no record serves twice | 22 | 49 | 53 | 48 | 45 |

**Waiting without a limit loses the whole gain** where most continuations fail, as CA25O found. A patience of two loses nothing measurable.

**So the client to use is CA25P's, as it is.** It already sends the first success the ordinary way. A small patience is a harmless addition. The inspection and its allowance should stay out of it.

## 2. How it is built

**Waiting** (`Waits`). Successes are served by the ordinary search until one of them has given an answer, or the patience is over. If a success is left then, there is one inspection, and the rest is served as it says. If none is left, nothing is inspected.

**The purse** goes into a call and comes out of it. An inspection is paid from what earlier calls have left, and CA25N's rule may limit each one.

**What an inspection decides** (`Client.way-for`):

- **No common key:** one record serves all successes.
- **A common key:** each success uses the record of its scope.
- **The allowance ended first:** the caller has chosen, scoped records or no records at all.

**The run is one stream** with a note for each inspection and each end of a call. So the statements about cost speak of the same object as those about answers.

## 3. The contract

| Statement | Name | Premise |
| --- | --- | --- |
| The answers of each call in order, and its status, are the search's | `calls-right`; for a client that searches on, `calls-search` | none |
| Every pair has the search's own decisions and spare fuel | `calls-states` | none |
| Each inspection is paid from what was left, within the rule, and all together stay within the allowance | `calls-paid`, `calls-within` | none |
| No call is inspected before its first answer | `calls-calm` | the patience lasts (`AllPatient`) |

**The guarantee about the first answer needs its premise.** Without a limit to the patience the premise is always true. With a limit it says that one of the first successes gives an answer. `not-every-patience` is the counterexample: a patience of one, and a first success that fails.

**These statements count looks and comparisons** in the model of CA25N. They bound no time, no bytes, and not the work of collecting keys or making records.

## 4. Measurements

Medians of seven interleaved rounds after a warm-up, 166 requests. About 4 ms for the start are taken off, and repeated requests are divided. Ranges are often 20 to 30% around the median, so differences below that say little. `recorded/` has ranges, allocation and all samples.

**The first answer, ms:**

| Trees | Search | CA25P | Always waits | Waits for 2 | Waits for 2, allowance 0 | Inspects at once |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `loose 40`, the first success goes on | 0.03 | 0.03 | 0.03 | 0.04 | 0.06 | 10.4 |
| only the last one goes on | 189 | 17 | 200 | 19 | 19 | 16 |
| `captured 40`, the first success goes on | 0.04 | 0.02 | 0.05 | 0.03 | 0.03 | 8.6 |
| the first 820 fail | 11 | 7.2 | 11 | 11 | 7.5 | 11 |

- **Even a bad first answer comes sooner with records** than by waiting for it. The guarantee "nothing is prepared before an answer" is kept by "always waits", and it costs 200 ms instead of 17.
- **An inspection of `captured 40` costs about 4 ms** and gives back nothing. It reads the whole first tree (1,721 nodes) to learn that there is a common key.

**No records if the allowance ends:** then everything is as slow as the search (`loose` 213 to 242 ms, `captured` 161). In `triangle 60` it takes 36 ms, less than with records and still more than the search with 22.

**Eight calls with one allowance,** `loose 20`, ms for all:

| Allowance in looks | Inspections that ended | Then scoped records | Then no records |
| --- | ---: | ---: | ---: |
| Enough (4,016 are used) | 8 | 41 | 40 |
| 1,600 | 3 | 41 | 75 |
| 0 | 0 | 40 | 94 |

The search takes 73, CA25P 42.

**Skipped preparation and record size,** from the account (`recorded/saved.txt`), one call:

| Trees | Client | Successes without an answer | Inspections | Records used | Their entries |
| --- | --- | ---: | ---: | ---: | ---: |
| `loose 40`, all go on | always waits | 0 of 41 | 1 | 1 | 861 |
| only the last goes on | always waits | 40 of 41 | 0 | 0 | 0 |
| | waits for 2 | 40 of 41 | 1 | 1 | 861 |
| `captured 40`, none goes on | always waits | 861 of 861 | 0 | 0 | 0 |
| | waits for 2 | 861 of 861 | 1 | 41 | 861 |
| `triangle 60`, all go on | waits for 2 | 0 of 61 | 1 | 60 | 1,830 |

**Skipping the preparation is what makes these cases slow.** The skipped inspection and 861 entries would have cost about 20 ms and saved 180.

**Counted in the compiled program,** `loose 12`, all answers: comparisons of keys are 45,946 with the inspection and 46,811 without. The inspection asks 1,170 times whether two keys are equal, and saves 1,238 questions whether a key belongs to the second tree. That is all it can save.

**Live memory,** `captured 40`: 0.45 MB with an allowance of zero, the same as CA25P, 0.82 with an inspection, which holds the first tree's reached part. The search holds 0.25.

## 5. Controls

**Closed cases by `refl`,** with results written by hand:

- an answer from the last success, with no inspection after it, and the same with a patience of one, where it comes too early
- an allowance that ends in the second call, a limit for each inspection, no comparison left, and a call that leaves its share to the next one
- a common key, with the inspection ended and not ended, and a decision of the caller
- cuts before and after the patience has ended

**One value that I wrote by hand was wrong.** I expected no common key once the caller has decided the only one. The inspection still finds it, as the reached parts keep a decided split with its other side failed. That is harmless: the records' scopes don't count decided keys. A second one, for a compiled request with a common key at the end, forgot that reading stops there. Both were corrected by reasoning from the definitions.

**Two wrong ways:** `too-much`, where every call has the whole allowance, and `contradicts`, where one record serves all successes though nobody knows that there is no common key.

**Four refused files,** each with an accepted twin: `CalmTooEarly`, `AllowanceAgain`, `CutForgotten`, `InspectedForNothing`.

**The compiled programs** agreed with an account in Python on 58,099 requests, 31 of them with results written by hand. The requests are a fixed sample of all small ones. The account lists ways and joins them, and doesn't search.

**Six wrong programs,** all noticed:

| Wrong | Requests that differ |
| --- | ---: |
| each call has the whole allowance | 1,733 |
| only the first success is waited for | 970 |
| an inspection that didn't end counts as "no common key" | 1,544 |
| a cut of a success that was waited for is forgotten | 3,303 |
| there is an inspection after the last success | 4,182 |
| the limit for one inspection is forgotten | 968 |

## 6. Limits

- **One kind of inspection.** It asks for a common key. One that could tell `captured` from `triangle`, where records do harm, might still pay. That needs evidence about reuse and is left to the steps that study it.
- **Records aren't limited in size here.** The allowance is for inspections only.
- **The patience counts successes, not work.** A single success can be dear.
- **No records after the allowance has ended** is slower than the landed search in `triangle` (36 ms against 22), since the client still cuts the second tree down to its reached part and carries the scopes.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Time is measured and not proved.

## 7. Recommendation

1. **Keep CA25P's client for records, without an inspection.**
2. **Add a small patience only if a caller wants it.** Never wait without a limit by default.
3. **Don't build an inspection allowance into this client.** CA25N's allowance remains right where a test decides between a product and a search, without scoped records.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca26r/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes 3 to 17 minutes. `saved` needs no compiler.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca26r/roots.txt)`. Inventory: `agda/caf3/inventory/CA26R.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=9bae6434adebca59ee41a5746efa68aa2b2c683a agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
