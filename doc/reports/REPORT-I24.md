# Report: step I24 (where the time of a proof's registration goes)

24 December 2026 · Claude for Timothy Barbour · Brief: "I24" in `doc/TASK-LEAN-AFTER-451.md` · Measurements `scripts/i24/` · Prototype and tests `Cleap/Tests/I24Registration.lean` · Trace `doc/trace/I24.md` · Base: main `e9da3fd`

> **Correction, 24 December 2026 (found by step I31).** The timings below were taken without this project's compiler option `backward.match.sparseCases = false`, because `lake env lean` doesn't apply it. I have measured the programs again with it: section 11 has the new figures beside the old. **The three recommendations and their order stand.** The absolute times in sections 1, 3, 4 and 6 are superseded. The sizes, the tests and the census aren't affected.

## 1. Answer

**In registration, the time that grows is `Meta`'s.** `addGenTheorem` checks each proof with `Meta`, and the kernel then checks it again. On twelve nested shared bindings the first check takes 11 s and the second 0.04 s.

**A prototype that asks the kernel first registers the same theorem in 0.04 s.** Nothing is moved elsewhere: the kernel does what it did before, and `Meta`'s check is gone. The same requests are refused, with the same messages, except in the two cases of section 7.

**Registration isn't where most of the time goes.** On that query `@[logic] def` takes 31 to 38 s before `#logic_follows` starts. Nearly all of it is spent on six proofs about the generated program, and hardly any on writing the program (0.06 s).

| Where the time goes | Largest case | Time | Cause |
| --- | --- | --- | --- |
| The six evidence proofs of a lift, shared values | `share 12` | 29.3 of 29.4 s | each proof is built once for each *use* of a shared value |
| The proof that the table of sites is flat, many sites | `full 6` | 13.3 of 13.9 s for typing as a whole | Lean's case split over one alternative for each site |
| `Meta`'s check in `addGenTheorem` | `share 12` | 11.0 of 11.1 s | the same comparison is made again at each use |
| The kernel's check | `full 6` | 0.07 s | |

**Recommendation.** Do the first two before the third (section 8). They help every `@[logic] def`. The third helps `#logic_follows` and `#logic_graph`, and needs its own review because every generator uses the function. I changed no production code.

## 2. Conditions

- Four virtual cores, Intel Xeon at 2.10 GHz, 24 December. Lean 4.36.0, the repository's pin. Nothing else of mine ran beside the main measurement. It is a virtual machine, and single runs of one case differ by up to about half.
- `scripts/i24/measure.py run RAW` starts a new process for each case, three times, with a timeout of 600 s for each. No case reached it.
- **Cold** is the first run of a phase in a new process, with the compiled files already in the file cache. **Warm** is a repeat in the same process: four for each process, two for `full 6` and `share 10`, one for `share 12`. A cold disk was not measured.
- Each run starts from the same environment, and is undone.
- Tables show medians in milliseconds, with the least and the greatest value in brackets where they matter. The first number of runs is cold, the second warm.

The families are REP2's: `right k` nests `k` choices to the right, `full k` is a complete tree with `2 ^ k - 1` choices, and `share k` is `let x1 := (false <|> true); let x2 := (x1 <|> x1); …`. The control, `numeral k`, is another generator: `#logic_graph` on a query that returns the number `k` or a value that always fails.

`scripts/i24/results.txt` has all the phases of all 23 cases, including the smaller sizes, as `scripts/i24/measure.py show RAW` prints them.

## 3. `#logic_follows`, phase by phase

| Case | Runs | Command, cold | Command, warm | Request read | Compared by the kernel | `Meta.check` | `addDecl` | of it, kernel | Record |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `right 8` | 3, 12 | 44.4 (44.0–48.8) | 42.5 (40.5–64.1) | 3.9 | 8.2 | 15.5 (14.4–22.8) | 8.4 | 8.0 | 0.26 |
| `right 16` | 3, 12 | 83.0 (81.4–110) | 82.6 (77.5–109) | 5.8 | 15.6 | 29.4 (27.6–42.8) | 17.4 | 15.9 | 0.65 |
| `right 32` | 3, 12 | 172 (170–173) | 166 (159–198) | 9.8 | 33.4 | 58.0 (54.7–90.9) | 35.7 | 33.9 | 1.3 |
| `full 4` | 3, 12 | 78.2 (74.9–101) | 74.4 (73.0–83.0) | 8.2 | 22.1 | 40.2 (26.1–43.5) | 22.0 | 21.8 | 0.72 |
| `full 5` | 3, 12 | 186 (158–224) | 171 (150–216) | 9.3 | 31.6 | 56.6 (53.5–71.1) | 32.9 | 32.6 | 1.3 |
| `full 6` | 3, 6 | 358 (305–415) | 338 (286–364) | 17.6 | 62.1 | 122 (102–149) | 71.5 | 65.6 | 2.1 |
| `share 6` | 3, 12 | 206 (198–226) | 202 (197–288) | 7.3 | 18.8 | 158 (140–229) | 20.2 | 18.5 | 0.49 |
| `share 8` | 3, 12 | 701 (608–776) | 703 (602–968) | 12.8 | 35.4 | 661 (575–861) | 27.3 | 27.8 | 1.3 |
| `share 10` | 3, 6 | 2611 (2589–2624) | 2768 (2635–3318) | 11.5 | 30.9 | 2685 (2330–2876) | 32.6 | 36.7 | 3.4 |
| `share 12` | 3, 3 | 9887 (9335–10107) | 10319 (10111–11151) | 12.1 | 37.0 | 11009 (9444–11313) | 39.8 | 42.0 | 12.3 |

- **The columns from "Request read" to "Record" are separate stretches of time**, except "of it, kernel", which is part of `addDecl`. The rest of `addDecl` is Lean's bookkeeping, and is too small to tell from noise.
- **The kernel computes the equation twice**: once to find out whether the proof exists, and once when it is added. That is the cost of a clear answer before anything is declared.
- **The comparison of the proof's type with the statement** takes under 1 ms everywhere. `Meta`'s time is all in `Meta.check`.
- What the command takes beyond these phases is its report, mostly printing the labels: about 30 ms at 32 sites.
- The record takes 12 ms on `share 12` after `Meta`'s check, and 0.1 ms after the prototype's. It is the same work. I guess that it includes freeing `Meta`'s tables, which are emptied when the environment changes; I haven't checked that.

**Why `Meta`'s check doubles.** Lean keeps a table of finished comparisons, so that a pair is compared once. In Lean 4.36 the public `isDefEq` empties that table each time it is called (`Lean/Meta/Basic.lean`, line 2708, where a comment calls it a workaround). Reduction through an equality calls the public function (`Lean/Meta/WHNF.lean`, line 157), and the translation of a term is full of such reductions. On `share 4` a trace shows 506 results stored, 13 found again and 55 left at the end. REP2's reading, that a shared value is walked again at each use, is right as to the effect. Reductions through an equality alone, in a small example of mine, did not double, so I don't claim that this is the whole cause.

## 4. `@[logic] def`, phase by phase

| Case | Command, cold | Command, warm | Source and skeleton | Program | mono | good | typed | alts | legal | keys |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `right 8` | 411 (378–575) | 399 (376–563) | 9.7 | 31.9 | 14.2 | 16.3 | 309 | 13.7 | 12.4 | 16.0 |
| `right 16` | 1164 (1154–1742) | 1187 (1091–1617) | 16.5 | 55.1 | 21.1 | 24.7 | 992 | 18.4 | 19.9 | 21.8 |
| `right 32` | 5025 (4893–7456) | 5654 (4811–7222) | 38.5 | 129 | 44.8 | 52.7 | 5108 | 30.8 | 39.6 | 44.1 |
| `full 4` | 1065 (985–1214) | 1099 (980–1409) | 15.7 | 51.8 | 18.9 | 23.2 | 900 | 16.7 | 16.9 | 20.3 |
| `full 5` | 4381 (4324–4760) | 4957 (4332–5951) | 25.6 | 101 | 32.3 | 37.1 | 4193 | 25.1 | 31.1 | 32.8 |
| `full 6` | 12196 (10934–13842) | 12648 (10685–15084) | 57.5 | 220 | 58.8 | 70.7 | 13253 | 56.9 | 74.8 | 72.1 |
| `share 6` | 642 (627–658) | 647 (572–807) | 12.0 | 40.2 | 63.4 | 75.5 | 407 | 48.6 | 50.4 | 62.3 |
| `share 8` | 1855 (1786–2304) | 1842 (1678–2642) | 10.1 | 34.2 | 159 | 201 | 923 | 137 | 171 | 179 |
| `share 10` | 8202 (7810–9472) | 7605 (6491–9072) | 14.1 | 46.6 | 756 | 930 | 3352 | 583 | 782 | 869 |
| `share 12` | 31019 (30600–31103) | 37769 (33792–38213) | 18.3 | 59.2 | 2731 | 3454 | 12658 | 2481 | 3747 | 4267 |

"Program" is the lifted program written, declared and recorded. The other columns are the proofs that the lifter adds: monotone, good, typed, at most two alternatives, legal, and consistent keys. The phases don't overlap. They were taken from a copy of the last part of the command (`liftPhases`), which leaves the same names as the command. Their sum is within a quarter of the command's time, which was taken separately.

**Shared values: every proof doubles.** The tactics first unfold the program with `simp only`, which puts the value of each `let` in place of its name. They then walk through the result, and prove the same goal again at each use. Section 5 shows it in the proofs: `share 6` and `full 6` give proofs of the same size as trees, although one query has 6 choices and the other 63.

**Many sites: one lemma.** In `right` and `full` almost all the time is in "typed", and there in `ctx_flat`, the lemma that every site has a flat type. Its `simp only … at h` makes Lean derive a case split for the generated table, which has one alternative for each site. With Lean's profiler on, that derivation (`ctxR.match_1.splitter`) takes 4.5 of the 5.1 s of `ctx_flat` on `full 5`. The proof of typing itself takes 0.15 s. From 31 to 63 sites the time grows about threefold.

## 5. Sizes

Nodes as a tree, then distinct subterms.

| Case | Program | Statement | Registered proof | mono | good | typed | alts | legal | keys |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `right 32` | 837 / 369 | 23 / 21 | 27 / 20 | 27,301 / 653 | 54,395 / 3,360 | 15,741 / 793 | 15,111 / 552 | 54,919 / 819 | 14,605 / 851 |
| `full 6` | 1,643 / 653 | 23 / 21 | 27 / 20 | 16,351 / 1,185 | 33,777 / 1,819 | 12,281 / 1,506 | 11,031 / 1,048 | 34,797 / 1,468 | 10,029 / 1,093 |
| `share 6` | 179 / 85 | 23 / 21 | 27 / 20 | 16,351 / 159 | 33,777 / 269 | 12,281 / 195 | 11,031 / 136 | 34,797 / 185 | 10,029 / 181 |
| `share 8` | 237 / 107 | 23 / 21 | 27 / 20 | 91,743 / 197 | 186,993 / 382 | 62,457 / 241 | 57,367 / 168 | 191,085 / 229 | 53,293 / 223 |
| `share 10` | 295 / 129 | 23 / 21 | 27 / 20 | 473,183 / 235 | 956,529 / 515 | 303,097 / 287 | 282,647 / 200 | 972,909 / 273 | 266,285 / 265 |
| `share 12` | 353 / 151 | 23 / 21 | 27 / 20 | 2,318,431 / 273 | 4,661,361 / 668 | 1,425,401 / 333 | 1,343,511 / 232 | 4,726,893 / 317 | 1,277,997 / 307 |

The registered proof of the control `numeral 7` has 12,365 nodes, 486 of them distinct.

- **The registered proof has one size for every query.** Neither its size nor sharing in it explains the time: the computation behind `Eq.refl` does.
- **The evidence proofs hold little that is distinct**: 4.7 million nodes and 668 distinct subterms for goodness on `share 12`. A walk that remembers proved goals would have correspondingly little to do.
- **A correction to REP2's report.** Its script counts only leaves as distinct subterms, because an early `return` skips the entry of applications and binders. So "35 nodes, 10 distinct" in its section 6 understates the distinct count. My copy counts them all. I left REP2's files alone.

## 6. Before and after

The whole registration, warm, production's order against the prototype's, run in turn in the same process.

| Case | `Meta` first | Kernel first | Factor | Whole command, warm |
| --- | --- | --- | --- | --- |
| `right 8` | 24.5 (23.0–35.6) | 8.4 (8.0–14.9) | 3 | 42.5 (40.5–64.1) |
| `right 16` | 46.8 (45.8–69.3) | 16.8 (16.1–24.1) | 3 | 82.6 (77.5–109) |
| `right 32` | 95.1 (88.0–149) | 35.7 (32.6–53.5) | 3 | 166 (159–198) |
| `full 4` | 64.5 (42.9–69.6) | 22.2 (14.8–24.4) | 3 | 74.4 (73.0–83.0) |
| `full 5` | 90.5 (86.9–123) | 32.8 (31.0–50.1) | 3 | 171 (150–216) |
| `full 6` | 194 (169–245) | 65.4 (58.0–86.3) | 3 | 338 (286–364) |
| `share 6` | 177 (159–259) | 19.9 (17.3–28.1) | 9 | 202 (197–288) |
| `share 8` | 688 (602–900) | 25.2 (23.3–36.7) | 27 | 703 (602–968) |
| `share 10` | 2721 (2369–2911) | 34.4 (29.4–53.8) | 79 | 2768 (2635–3318) |
| `share 12` | 11061 (9497–11369) | 38.9 (38.7–40.7) | 284 | 10319 (10111–11151) |
| `numeral 1` | 60.2 (52.0–77.9) | 15.0 (13.9–20.5) | 4 | 242 (209–344) |
| `numeral 3` | 126 (114–179) | 18.1 (16.7–27.9) | 7 | 450 (384–607) |
| `numeral 5` | 531 (413–585) | 30.6 (26.3–36.6) | 17 | 1313 (1138–1690) |
| `numeral 7` | 1656 (1305–1996) | 26.0 (23.1–35.7) | 64 | 5263 (3857–6040) |

**Is work moved?** No. The prototype's `addDecl` takes as long as production's (39 and 40 ms on `share 12`), and the time of `Meta.check` appears nowhere else.

**The control has the same defect, and more of it elsewhere.** On `numeral 7` the check takes 1.6 of the command's 5.3 s. Most of the rest, 3.6 of 5.5 s in one profiled run, is `Meta` computing the same thing while the generator elaborates its proof. So for `#logic_graph` the prototype saves about a third, and the command's own time still multiplies.

**On the library.** `scripts/i24/census.lean` checks all 26,431 generated theorems again, both ways. Both accept every one.

| Theorems | Number | `Meta` | Kernel |
| --- | --- | --- | --- |
| Of commands that record what they generate, such as `#logic_graph` | 4,403 | 70 s | 22 s |
| Without a recorded command, mostly evidence proofs, which don't go through `addGenTheorem`; a few hundred do | 22,028 | 49 s | 22 s |

So a build of everything would save about 75 s of processor time at most, spread over many modules. The slowest theorems are the `graph_iff` of `Cleap/Bridge/G12Undef.lean`, at 1.9 s against 0.03 s.

## 7. The prototype, its tests and what it would change

`Order.kernelFirst` in `Cleap/Tests/I24Registration.lean`: the same instantiation, and the same refusal of metavariables and orphan matchers. Then `addDecl`, inside `Atomic.attempt`. Only if the kernel refuses is `Meta` asked, for its message. If `Meta` has no objection, the kernel's words are used. Then the record and the checkpoint, as before.

Each request below runs by production, by a copy of production with clocks, and by the prototype. The three must leave the same message, theorem, record count and axioms, and add the same constants (`agree`). Each request is undone, so no real declaration takes the new path.

| Request | Outcome, by all three |
| --- | --- |
| A good proof | added, one record, no axioms |
| A wrong theorem type | refused: "proof does not have its statement" |
| An ill-typed proof | refused, with `Meta`'s message about the application |
| A free local | refused by the kernel |
| A metavariable for a term, or for a universe level | refused: "not fully determined" |
| A hidden dependency on an undeclared name | refused: unknown constant |
| A hidden dependency on an orphan matcher | refused before either check |
| A hidden dependency on an axiom | added, and the axiom is in the profile; refusing it is the audit's work |
| A name that is taken | refused, and the earlier theorem stays |
| An injected failure after the declaration, then a retry | nothing left, then added and recorded |
| 12 theorems of `#logic_follows` and 55 of `#logic_graph`, registered again | the same statement, proof, one record and the original's axioms |

**Where they differ.** The prototype accepts what the kernel accepts. Production accepts what `Meta` and the kernel both accept. The first can only be more. Three differences are pinned as tests:

1. **Transparency.** `seven = 7`, for an irreducible `seven`, is refused by production and accepted by the prototype. A generator that relied on `Meta` to notice such an unfolding would lose the diagnostic. The theorem is still proved.
2. **Resources.** With a small heartbeat limit, production stops on a proof that the prototype accepts. The kernel has the same limit, and counts its own work against it.
3. **Without the wrapper that every generator has**, a refusal by the kernel leaves the name behind in production, and nothing in the prototype.

**Residual risk**

- **Trust doesn't change.** The kernel decides in both.
- **A second opinion is lost.** Today an error in the kernel would also have to pass `Meta`. The weekly run of two other kernels is the stronger form of that check.
- **A refused proof costs more**, since both checks run.
- **A message could change** where the kernel and `Meta` object to different faults of one proof. `Meta` is still asked first for the message, so I expect no change, and found none.

**What a production change would have to keep:** the refusals before the check; the kernel error raised at once, with asynchronous elaboration off, which `Atomic.attempt` does; the rollback of the name that Lean leaves behind; the old message on a refusal; the record only after the kernel's yes; the checkpoint after the record.

## 8. Recommendation

In this order, each as its own step with its own review.

1. **Prove a shared value once in the evidence tactics.** Either keep the `let` and prove a lemma at the binding, or remember proved goals during the walk. This is 29.3 of 29.4 s on `share 12`. The sizes in section 5 suggest that the work would then grow with the query. I have not tried it.
2. **Prove `ctx_flat` without a case split over the table of sites**, for example by a decision on the list of sites, checked by the kernel. This is about nine tenths of the time for queries with many sites. I have not tried this either.
3. **Adopt the kernel-first order in `addGenTheorem`**, or offer it to `#logic_follows` alone, which has already asked the kernel. The gain is measured. The change is about ten lines, but every generator runs through it.

If only one thing is done for users of `#logic_follows`, the third is the smallest. By itself it leaves them waiting for the lift.

## 9. Limits

- The largest sizes are REP2's. I don't extrapolate beyond them.
- The parts of `#logic_graph` before its registration were profiled once, on one query, and are not split into phases.
- The profiler slows what it measures, so its figures serve only as shares.
- These are observations on one machine, and prove nothing. What is proved is the theorems that the kernel accepted.

**Trusted inputs:** the kernel; Lean's clock; for the attribution, that the timed copies do what the commands do. That was checked by outcome, by the names left and by the theorem written, and not by proof.

## 10. Commands and outcomes

On `e9da3fd` plus this step.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1850 jobs |
| `lake test` | passed: 36,790 declarations, no violations |
| `lake exe coverage` | passed: 36,416 pairs in 759 modules, no pin changed |
| `lake exe inventory` | passed after `--write`: 820 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, with the new files added to git | passed |
| `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed (11, 10 and 7 files) |
| `python3 -m mypy --strict scripts/i24/measure.py` | passed |
| `scripts/i24/measure.py run RAW` | sections 3 to 6, 36 minutes; again for section 11 |
| `lake env lean scripts/i24/census.lean` | section 6 |

My first version of the test module held a structure with a field in `MetaM`. The audit refused the theorems that Lean adds to a structure, because their types reach `Classical.choice`. The module now uses a pair, and no exception was added.

Left to CI: a build from nothing, and the integration scripts' self-tests. This step doesn't change those scripts.

## 11. Measured again with the project's options

`lakefile.toml` sets `backward.match.sparseCases = false`, which decides how Lean compiles a `match`. `lake build` and `lake lean` apply it. `scripts/i24/measure.py` used `lake env lean`, which doesn't. It now uses `lake lean`, and `measure.lean` stops if the option is missing. The conditions are those of section 2. Times are in milliseconds, warm, as medians.

**`@[logic] def`**, old → new:

| Case | Command, old | Command, new | mono | good | typed | alts | legal | keys |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `right 8` | 399 (376–563) | 505 (462–620) | 14.2 → 21.5 | 16.3 → 25.5 | 309 → 352 | 13.7 → 18.4 | 12.4 → 19.5 | 16.0 → 24.3 |
| `right 16` | 1187 (1091–1617) | 1426 (1127–1465) | 21.1 → 33.1 | 24.7 → 39.4 | 992 → 1167 | 18.4 → 29.6 | 19.9 → 31.7 | 21.8 → 35.7 |
| `right 32` | 5654 (4811–7222) | 5169 (4224–5773) | 44.8 → 57.4 | 52.7 → 71.1 | 5108 → 4570 | 30.8 → 48.9 | 39.6 → 58.1 | 44.1 → 63.8 |
| `full 4` | 1099 (980–1409) | 1215 (992–1263) | 18.9 → 30.4 | 23.2 → 34.2 | 900 → 1044 | 16.7 → 26.8 | 16.9 → 28.9 | 20.3 → 32.9 |
| `full 5` | 4957 (4332–5951) | 4797 (4093–5171) | 32.3 → 48.0 | 37.1 → 57.4 | 4193 → 4080 | 25.1 → 39.0 | 31.1 → 47.8 | 32.8 → 46.4 |
| `full 6` | 12648 (10685–15084) | 17224 (16164–17889) | 58.8 → 79.5 | 70.7 → 99.2 | 13253 → 15795 | 56.9 → 73.3 | 74.8 → 91.5 | 72.1 → 85.1 |
| `share 6` | 647 (572–807) | 799 (631–900) | 63.4 → 63.9 | 75.5 → 80.8 | 407 → 423 | 48.6 → 58.7 | 50.4 → 67.7 | 62.3 → 77.1 |
| `share 8` | 1842 (1678–2642) | 2630 (2303–2925) | 159 → 225 | 201 → 280 | 923 → 1145 | 137 → 195 | 171 → 260 | 179 → 254 |
| `share 10` | 7605 (6491–9072) | 9151 (8056–10519) | 756 → 958 | 930 → 1187 | 3352 → 4392 | 583 → 805 | 782 → 1038 | 869 → 1140 |
| `share 12` | 37769 (33792–38213) | 40404 (36200–41240) | 2731 → 3767 | 3454 → 5555 | 12658 → 17521 | 2481 → 3875 | 3747 → 3946 | 4267 → 5153 |

**`#logic_follows`**, and `#logic_graph` for `numeral`:

| Case | Command, old | Command, new | `Meta` first, old | `Meta` first, new | Kernel first, old | Kernel first, new |
| --- | --- | --- | --- | --- | --- | --- |
| `right 8` | 42.5 (40.5–64.1) | 64.1 (56.0–77.2) | 24.5 (23.0–35.6) | 37.2 (26.2–42.3) | 8.4 (8.0–14.9) | 12.9 (9.3–15.4) |
| `right 16` | 82.6 (77.5–109) | 127 (86.8–143) | 46.8 (45.8–69.3) | 78.2 (48.4–88.2) | 16.8 (16.1–24.1) | 25.7 (16.2–30.6) |
| `right 32` | 166 (159–198) | 286 (213–305) | 95.1 (88.0–149) | 165 (144–188) | 35.7 (32.6–53.5) | 59.1 (52.2–68.3) |
| `full 4` | 74.4 (73.0–83.0) | 113 (75.1–134) | 64.5 (42.9–69.6) | 70.0 (44.6–79.8) | 22.2 (14.8–24.4) | 23.5 (15.2–26.0) |
| `full 5` | 171 (150–216) | 243 (192–265) | 90.5 (86.9–123) | 136 (103–148) | 32.8 (31.0–50.1) | 49.0 (35.8–55.0) |
| `full 6` | 338 (286–364) | 484 (446–495) | 194 (169–245) | 251 (193–294) | 65.4 (58.0–86.3) | 94.7 (68.0–110) |
| `share 6` | 202 (197–288) | 306 (287–335) | 177 (159–259) | 235 (188–281) | 19.9 (17.3–28.1) | 25.8 (20.8–29.1) |
| `share 8` | 703 (602–968) | 985 (773–1219) | 688 (602–900) | 960 (882–1087) | 25.2 (23.3–36.7) | 39.6 (35.5–44.4) |
| `share 10` | 2768 (2635–3318) | 3739 (2906–3892) | 2721 (2369–2911) | 3497 (2648–3910) | 34.4 (29.4–53.8) | 45.5 (32.9–52.1) |
| `share 12` | 10319 (10111–11151) | 14134 (13820–15420) | 11061 (9497–11369) | 14627 (14529–15804) | 38.9 (38.7–40.7) | 60.1 (51.4–64.4) |
| `numeral 1` | 242 (209–344) | 273 (238–348) | 60.2 (52.0–77.9) | 79.4 (56.7–85.7) | 15.0 (13.9–20.5) | 22.4 (15.9–23.5) |
| `numeral 3` | 450 (384–607) | 589 (469–705) | 126 (114–179) | 183 (153–206) | 18.1 (16.7–27.9) | 27.4 (21.9–33.1) |
| `numeral 5` | 1313 (1138–1690) | 1772 (1331–1804) | 531 (413–585) | 591 (441–617) | 30.6 (26.3–36.6) | 33.9 (23.0–39.4) |
| `numeral 7` | 5263 (3857–6040) | 6179 (5069–6608) | 1656 (1305–1996) | 1997 (1668–2342) | 26.0 (23.1–35.7) | 36.8 (27.0–59.3) |

**The difference between old and new isn't the option's effect.** The machine was slower in the second series: `numeral 7`, and the kernel's own times, went up too. To see the effect I ran three programs with and without the option in turn, four times each:

| Case, phase | Without the option | With it |
| --- | --- | --- |
| `full 5`, typed | 5,625 (4,284–6,317) | 3,089 (2,925–3,580) |
| `right 16`, typed | 1,169 (1,116–1,385) | 866 (760–945) |
| `share 10`, whole command | 7,990 (6,839–8,386) | 7,184 (6,297–8,607) |

So the option nearly halves the proof of typing on a query with many sites. For shared values the difference is within the noise.

**What this means for the recommendations**

1. **Shared values.** The six proofs still take nearly all of the time on `share 12`, 39.8 of 40.4 s, and still double. Step I25 has tried the remedy.
2. **The table of sites.** "Typed" is still by far the largest part: 4.1 of 4.8 s on `full 5`, 15.8 of 17.2 s on `full 6`. One `simp` step does most of it, in a profile of `full 5` 2.3 s with the option and 4.2 s without. The gain to be had is smaller than section 4 suggests, by about the factor above. Step I26 has tried the remedy.
3. **Kernel first.** On `share 12` production's order takes 14.6 s and the prototype's 0.060 s, a factor of about 240. The old factor was 284.

**What wasn't affected.** All 358 sizes agree with the old ones. The tests in `I24Registration` and the library that the census reads were built by Lake, with the option. I didn't repeat two single observations: the trace of `share 4` in section 3, and the profile of `numeral 7` in section 6.

`scripts/i24/results.txt` has all phases of the new series, and `scripts/i24/results-without-option.txt` those of the old.
