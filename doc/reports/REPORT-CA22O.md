# Report: step CA22O (one report, indexed keys and the shorter key list together)

26 December 2026 · Claude for Timothy Barbour · Brief [CA22O](../TASK-AGDA-CA22.md#ca22o) · Builds on [CA20F](REPORT-CA20F.md), [CA21K](REPORT-CA21K.md), [CA21L](REPORT-CA21L.md), [CA19G](REPORT-CA19G.md) · Trace [`doc/trace/CA22O.md`](../trace/CA22O.md) · Base `1a04decf` · Sources [`agda/clients/CA22O/`](../../agda/clients/CA22O), [`agda/test/refused/CA22O/`](../../agda/test/refused/CA22O), [`agda/ca22o/`](../../agda/ca22o)

## 1. Answer

**The parts fit together, and the result is still CA20F's**: answers, verdict and the reason of an unknown status, for each kind of evidence, every route and every offer. So is the settled outcome. This holds for each choice of the two indexes, and is proved.

**With both indexes no key is compared with another key.** The two savings are independent. For joint demand they add up exactly in every case counted.

**For answers and verdict together it takes 30 to 70 per cent of CA20F's time on the larger hinted queries with a budget.** With the evidence of all draws `wider` takes 9 ms instead of 22, and with the sum's keys 31 instead of 44. What is left there is mostly CA20F's test at each skipped subtree, which CA22L removes. On the ordinary route it is 64 ms instead of 221. For small inputs nothing measurable changes.

It is a study in the verified core. The landed studies are unchanged, and nothing is adopted.

## 2. What is proved

| Statement | Name |
| --- | --- |
| Gathered with the index, the sum's keys are CA20F's list, in the same order | `Right.same-sum-keys`, from CA21L's `same-distinct` |
| The same for the keys of all draws | `same-draw-keys` |
| The search with any tools that agree gives CA15E's answers, status and skipped subtrees | `SearchRight.walk-kept` |
| So the report is CA20F's, with the solver's index or without, for any list of keys | `Right.same-made` |
| **The same quick observation as CA20F, reasons included** | `same-quick`, `same-ask` |
| The same settled outcome | `same-whole`, `same-outcome` |
| So answers, verdict and outcome are right for the reference | `answers-by`, `verdict-by`, `outcome-by` |

**CA19F and CA20F don't know the same, and nothing here says so.** `wider 4 3 4 2` has six keys in its sum and nine in all draws. At fuel 6 CA20F says `exhausted`, and CA19F `not-known` (`Controls.landed-says`). Agda refuses `SameKnowledge`, which equates the two.

**An index belongs to its list, by its type.** The solver's unknowns are places in a list of keys. Agda refuses `OtherIndex`, which gives the index of all draws to a solver with the sum's keys.

## 3. Counts

GHC's counters (`-fhpc`), with a process for each request, for answers and verdict together. "Comparisons" are of a key with one key of a list, while keys are gathered or a key's unknown is looked up. An account in Python predicts those of the gathering and the steps in its index, and the runner demands them.

| Query `t u b c`; fuel | Evidence | CA20F | One report | Keys gathered with an index | An index for the solver | Both |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Different keys: `wider 40 20 40 20`; 60 | the sum's | 25,440 | 23,670 | 21,900 | 1,770 | **0** |
| the same | all draws | 26,830 | 26,830 | 21,900 | 4,930 | **0** |
| Many unused: `wider 40 200 40 20`; 60 | all draws | 57,340 | 57,340 | 21,900 | 35,440 | **0** |
| Repeated keys: `weighed-in`, `b` 40, `t` 83; 40 | the sum's | 72,092 | 36,872 | 1,652 | 35,220 | **0** |
| Refuted at the root: `wider 81 20 40 20`; 60 | the sum's | 3,540 | 1,770 | 0 | 1,770 | **0** |
| Weak guard: `carried 3 60 2 2`; 64 | the sum's | 33 | 27 | 21 | 6 | **0** |
| Small: `wider 4 2 4 2`; 6 | the sum's | 84 | 69 | 54 | 15 | **0** |

- **The savings add up.** Gathering costs the same with either solver, and the solver costs the same with either gathering. The runner demands this for every case.
- **CA20F gathers the sum's keys twice**, once for the solver and once for the evidence. Here one list serves both.
- **One report and one search are made**, whatever is asked and in whichever order. The control makes two of each, and its result is proved to be the same. So only a count can tell.
- **On the ordinary route CA20F searches twice** if both parts are used: 119,804 calls instead of 59,902.
- **Most of the bits that are still compared belong to the status.** With both indexes, `wider` with the sum's keys still compares 4.2 million bits, and only 0.3 million with the evidence of all draws. The difference is CA20F's test at each skipped subtree. The step CA22L ([PR 767](https://github.com/trbarbour/cleap/pull/767)) replaces those tests by one. It isn't in this base, so I couldn't use it.

## 4. Times

An Intel Xeon at 2.30 GHz, nothing else running, normal optimisation, one warm-up and seven interleaved rounds. Each output was compared, and no run was stopped. The numbers are median milliseconds, with the range, for the whole process, about 3 ms of it being the start.

Answers and verdict together, with the sum's keys as evidence:

| Query | CA20F | One report | Gathered with an index | Solver's index | Both | Both, two reports |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Different keys | 44 (44 to 44) | 38 (37 to 38) | 37 (36 to 38) | **31** (31 to 32) | **31** (31 to 32) | 35 (34 to 36) |
| Many unused | 45 (43 to 50) | 37 (37 to 38) | 37 (37 to 38) | **31** (31 to 33) | **31** (30 to 35) | 35 (34 to 38) |
| Repeated keys | 26 (25 to 27) | 21 (20 to 22) | **17** (16 to 19) | 20 (19 to 27) | **16** (15 to 18) | 24 (23 to 35) |
| No budget | 13 (12 to 17) | 12 (12 to 14) | 12 (11 to 16) | 12 (12 to 16) | 12 (11 to 13) | 21 (19 to 22) |
| No package | 221 (208 to 231) | **64** (61 to 85) | 63 (61 to 63) | 64 (62 to 66) | 64 (61 to 68) | 63 (61 to 63) |
| Refuted at the root, weak guard, small, tiny | 3 to 4 | 3 to 4 | 3 to 4 | 3 to 4 | 3 to 4 | 3 to 4 |

CA20F against both indexes:

| Query | All draws, both parts | The sum's keys, answers alone |
| --- | ---: | ---: |
| Different keys | 22 (21 to 23), **8.7** (7.9 to 11.9) | 21 (21 to 22), **8.7** (7.6 to 9.2) |
| Many unused | 34 (34 to 36), **9.9** (8.5 to 10.9) | 21 (20 to 22), **8.7** (8.3 to 11.6) |
| Repeated keys | 26 (25 to 28), **16** (16 to 17) | 19 (18 to 19), **13** (13 to 18) |

- **Which index helps depends on the keys.** The solver's index matters where the keys differ, and the gathering index where they repeat. Neither costs anything measurable where it doesn't help.
- **The report without CA15E's counters is lighter**: 22 MB allocated instead of 75 for different keys, and 0.23 MB live instead of 1.71. That the counters are the cause is my reading. I didn't measure a version with them. For repeated keys the live memory stays 1.88 MB.
- **The verdict from the sum's keys costs more than the search**: 31 ms with it and 8.7 without. These are CA20F's tests at 250 skipped subtrees.
- **On the ordinary route CA20F holds the tree for its second search**, 97.9 MB live, against 0.10 here.
- **For small inputs the start of the process hides any difference.** CA21L timed the gathering alone, and found none for one to four keys.

## 5. What was checked

- **Outputs before counts.** 8,640 queries, 388,800 requests: `wider`, `carried`, `weighed-in`, and `area` for the ordinary route, with three kinds of evidence, CA20F, each choice of the indexes, and the control. They agree with CA18B's account in Python, which has its own search and solver.
- **Closed cases** in Agda, for all four choices at once: each reason, repeated keys, a cut behind the guard, no package, no keys at all, and a solver without a budget.
- **Two refused files**, each with an accepted twin.

## 6. Limits

- **CA19F's programs only**: draws, then one test of a known target against a sum.
- **The search is written once more.** CA15E's takes no index, and CA19G's can't say why a status isn't known. The proof ties the copy to CA15E's.
- **CA15E's two counters are left out of the report.** A user who reads them needs CA20F's.
- **The counts belong to this Agda and this GHC.**

## 7. Recommendation

1. **When CA19F or CA20F is revised, take the whole combination**: CA20F's list, gathered with CA21L's index, handed on to the evidence, CA19G's index for the solver, and one report. Each part keeps the observation, so they can also be taken one by one.
2. **Take CA22L's single test with it.** By the times above it is the largest cost left with the sum's keys as evidence. Together I expect about 9 ms where CA20F needs 44, but that isn't measured.
3. **Keep the report a data type with one constructor, and count the searches after an Agda upgrade.** The control shows that two reports give the same result.

These are inputs for the next design round. No decision of Tim's is needed for this step to land.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca22o/run.py check'`, about four minutes.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca22o/run.py measure 7 <raw.csv>'`, on an idle machine. The samples are in `agda/ca22o/raw.csv`, the summary in `measured.txt`.
- `agda/caf2/run.sh roots $(cat agda/ca22o/roots.txt)`: exit 0.
- `python3 agda/caf3/gate.py inventory --base 1a04decf`: passed.
- **The base has CA21K and CA21L as they were reviewed**: PR 752 at `5ee31314` and PR 751 at `dd92ba64`, with no change since. Their own `run.py check` passes there.
- **The times were taken before the two landed**, on a copy of main with their files added. No file that the program is made from has changed since. The outputs and counts were made again on the base, and are the same.
- `agda/scripts/check.sh`, all eight parts, runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Trusted: Agda, GHC, its counters, and the runner's account in Python.
