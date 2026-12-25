# Report: step I26 (`ctx_flat` without a case split over the sites)

24 December 2026 · Claude for Timothy Barbour · Brief: "I26" in `doc/TASK-LEAN-AFTER-476.md` · Theory `Cleap/Bridge/I26Flat.lean` · Trial `Cleap/Bridge/I26Emit.lean` · Tests `Cleap/Tests/I26FlatTests.lean` · Measurements `scripts/i26/` · Trace `doc/trace/I26.md` · Base: main `c524fd6`

> **Correction, 24 December 2026 (step I31).** The timings below ran without this project's compiler option `backward.match.sparseCases = false`, because `lake env lean` doesn't apply it. With it, production's proof takes 2.2 to 3.0 s on `right 32`, and not 4.9 s. It fails from 60 sites on in `right`, and not from 45. `full 6` still fails. The trial's times, the theorems, the tests and the census aren't affected, and neither are the conclusions. Details: `doc/reports/REPORT-I31.md`, section 7.

## 1. Answer

**The kernel can compute that a query's typing context is flat, and no case split is needed.** The theorem has the same statement and the same axioms as today's. On `right 32` the step takes 0.11 s where production takes 4.9 s, and the whole `@[logic] def` takes about 0.8 s where it takes 5.5 s.

**From 45 sites on in `right`, production doesn't prove `q.ctx_flat` at all.** Its proof meets Lean's limit of 200,000 heartbeats. The command says nothing, leaves the theorem out, and goes on by its second way. `full 6`, with 63 sites, is such a case. So the 13 s that REPORT-I24 gives for it were the time of an attempt that failed. That report didn't notice. The trial proves the theorem there in 0.33 s.

**On every typed query in the library, 951 of them, the trial gives production's answer**: flat on the same 741 and not flat on the same 210.

There are two versions. Both are proved to be sound.

| | With the list (`sites`) | Without it (`values`) |
| --- | --- | --- |
| What the kernel computes | the generated function agrees with a list of sites, and the list passes a test | the test on the function's own values |
| Taken from the reader, which isn't trusted | the list and a bound | a bound |
| `right 32`, `full 6` | 0.11 s, 0.33 s | 0.06 s, 0.21 s |
| Proof of `full 6`, distinct subterms | 362 | 19 |
| What else it gives | an exact decision, and the site where a list and a function differ | |

**Recommendation.** If production is to change, use the version without the list, and keep the reader for its messages (section 8). That is Tim's decision. I changed no production code.

## 2. The proposition and the theorems

For a query `q`, production proves

```lean
theorem q.ctx_flat : KicsLean.FlatCtx q.ctx
-- FlatCtx S := ∀ (p : Path) (a b : TypeCode), S p ≠ some (.data (.prod a b))
```

In words: no root of the query has a product type. The context comes from one generated function, `q.ctx := fun p => q.ctxR (List.reverse p)`. `q.ctxR` is a single `match` on the reversed path. It has the alternative `n, [] => some site` for each numbered site, `n, r => callee.ctxR r` for each call, and `none` as the default. Production unfolds it in the hypothesis and splits it. For that Lean first derives a splitter, a theorem with one premise for each alternative.

The trial's theorems are about any function `f : List Nat → Option Site`:

| Theorem | It says | Axioms |
| --- | --- | --- |
| `flatCtx_of`, `flatCtx_iff` | the context made from `f` is flat if, and only if, no value of `f` is a product root | none; `propext` for "only if" |
| `flatRead_of_flat` | if a list passes the test `Sites.flat`, nothing read from it is a product root, whatever its order, and even with repeated numbers | none |
| `flat_iff` | if the numbers are distinct, the test is exact | none |
| `Reads.iff` | `Reads f t n` says neither more nor less than that `f` is the table `t` and its numbers are below `n` | none |
| `flatCtx_of_sites` | `Reads f t n` and the test give a flat context | none |
| `Reads.flatCtx_iff` | for a table with distinct numbers, the test decides the proposition | `propext` |
| `flatCtx_of_values` | the same as `flatCtx_of_sites`, from the values of `f` and a bound | none |

`Reads` has five parts, and the kernel proves each by evaluation: the bound; the empty path; every number below `n` alone; every number below `n` with a longer path; and `k + n` for an unknown `k`, which is the default. The last two are statements about unknown paths. The kernel can still evaluate them, because Lean compiles the match to a chain of tests on the number.

The conditions that the brief names are treated so:

- **Order** makes no difference to the test. Reading takes the first entry for a number, so with distinct numbers order makes no difference there either.
- **A missing number and the default** read as `none`, which is flat.
- **Shadowing.** With repeated numbers the test is sufficient and not exact. An entry that is never read can make it refuse (`shadowed`).
- **Repeated numbers** have their own test, `Sites.distinct`. It is independent of the flatness test, and the trial's soundness doesn't use it.

## 3. The tests

| Case in the brief | Test | Result |
| --- | --- | --- |
| Generated tables, by all three routes | `none0`, `choice1`, `free1`, `mixed`, `nested` | proved |
| Empty and singleton tables | `none0`; `choice1`, `free1` | proved |
| A non-flat entry at each end | `first`, `last`, `ends` | refused, and the site is named |
| A duplicate with conflicting types | `conflicting`, `shadowed`; "a conflict that is read" and "a hidden conflict" in `withList` | the conflict that is read is refused by the kernel; the hidden one is sound, and named by the separate test |
| Rearranged independent entries | `mixedUp`, `order`, "rearranged" | proved |
| A wrong key | "a wrong key" | refused by the kernel, and the site is named |
| A stale table | a site too few, a site too many, another type, no list | each refused by the kernel, and the difference is named |
| A bound that is too small, or larger than needed | `withList` | refused; proved |
| A call to another definition | `calls1`, `calls` | refused, as by production |

In `withList` a list goes to the kernel as it is, without the reader, which would never make a wrong one. A generated function can't have two alternatives for one number: Lean itself refuses the second as redundant, and a test pins that. So conflicting duplicates occur only in lists.

**The stage of rejection.** Production tries the proof, and on failure uses the scoped theorem. The trial fails at the same place, and what follows is the same. The new messages come before the kernel is asked: the function can't be read, a site calls another definition, a number is listed twice, or a site has a product type. Production's message is `unsolved goals`, and nobody sees it.

**Conservative refusals.** There are two.

- *A call to a definition whose own table is flat.* The sites are in another table, and this trial doesn't join tables. Production fails there too. The library has 11 such queries.
- *A product in an entry that is never read.* It concerns the version with the list only, and Lean refuses such a function anyway.

**Statements, axioms, records and rollback.** `compare` runs production's own typing phase and the trial's on seven queries. The statements and axioms of `typed`, `ctx_flat` and `wellTyped_iff_raw` are equal, and so are their records as generated proofs. Production also leaves the equations of the match and its splitter, and the trial leaves nothing else. `injectedThenRetry` makes the kernel fail after the phase has done its work. Nothing remains, and a second try succeeds, for each route. `refusedThenRetry` does the same with a wrong proof under the theorem's own name.

## 4. Every generated table in the library

`scripts/i26/census.lean` reads every generated `ctxR`, and gives both proofs to the kernel.

| Queries with a typing theorem | Production | Trial, both versions |
| --- | --- | --- |
| 741 | has `ctx_flat` | proved, with the same axioms |
| 199 | has none | refused: a product |
| 11 | has none | refused: a call to another definition |

The other generated tables belong to functions and to queries without a typing theorem, for which production never tries this proof.

The largest table in the library has 18 sites, so the limit doesn't affect the library today. For the same reason adoption would save little in the library's build: none of its queries is near the sizes in section 5. I didn't measure that saving.

## 5. Times

**Conditions.** Four virtual cores, Intel Xeon at 2.10 GHz, Lean 4.36.0, and nothing else of mine running. Each case ran in three new processes, each with one cold run and two warm ones, so nine runs. The exception is `share 12`, which ran once. The timeout was 600 s for each process, and none reached it. The tables give the median of all runs in milliseconds, with the least and the greatest in brackets. `scripts/i26/results.txt` has every phase, with cold and warm apart. Single runs of one case differ by up to about half. "Cold" means a new process with the compiled files already in the file cache.

### The proof of `ctx_flat`

| Case | Sites | Production | With the list | Without it |
| --- | --- | --- | --- | --- |
| `right 8` | 8 | 309 (295–368) | 11.3 (8.6–15.2) | 6.6 (5.6–11.3) |
| `right 16` | 16 | 1000 (838–1273) | 32.1 (20.8–39.5) | 18.5 (12.4–21.7) |
| `right 32` | 32 | 4857 (4286–5643) | 113 (87.2–134) | 63.2 (43.4–99.3) |
| `full 4` | 15 | 933 (776–1164) | 31.3 (19.6–34.2) | 18.9 (11.3–20.8) |
| `full 5` | 31 | 4989 (4013–5480) | 110 (79.4–127) | 58.6 (42.5–69.1) |
| `full 6` | 63 | **fails** after 13794 (10015–15448) | 334 (302–472) | 212 (152–268) |
| `share 8` | 8 | 340 (270–379) | 12.4 (8.8–19.8) | 7.6 (5.6–9.6) |
| `share 10` | 10 | 450 (369–582) | 20.1 (14.7–22.4) | 10.5 (8.0–12.8) |
| `share 12` (one run) | 12 | 621 | 30.7 | 9.1 |

### Where that time goes

Production, with Lean's limit lifted so that `full 6` can finish. "Splitter" is a separate run that only derives the splitter. "The rest" is the proof when the splitter is already there. Because the runs are separate, the two don't add up exactly to the first column.

| Case | Production, no limit | Splitter | The rest | Kernel, part of the rest |
| --- | --- | --- | --- | --- |
| `right 16` | 876 (850–1284) | 809 (620–886) | 297 (237–332) | 6.5 |
| `right 32` | 4417 (4334–6382) | 4034 (3972–4371) | 935 (776–998) | 22.6 |
| `full 4` | 1066 (776–1079) | 679 (622–795) | 263 (242–282) | 8.1 |
| `full 5` | 4641 (4056–5284) | 4174 (3894–4316) | 858 (832–925) | 29.1 |
| `full 6` | 31879 (24853–34666) | 24710 (22063–30132) | 3170 (2664–3505) | 107 |
| `share 8` | 266 (251–336) | 169 (141–247) | 132 (98.2–133) | 3.6 |

The trial derives no splitter, and nearly all its time is the kernel's:

| Case | Read the list | Test it | Write the proof | Kernel, with the list | Kernel, without |
| --- | --- | --- | --- | --- | --- |
| `right 16` | 0.39 | 0.46 | 0.33 | 27.9 | 15.6 |
| `right 32` | 0.40 | 0.67 | 0.38 | 105 | 55.3 |
| `full 4` | 0.36 | 0.44 | 0.32 | 23.5 | 14.4 |
| `full 5` | 0.49 | 0.81 | 0.53 | 104 | 46.1 |
| `full 6` | 0.96 | 2.4 | 1.2 | 319 | 189 |
| `share 8` | 0.30 | 0.23 | 0.23 | 9.5 | 5.5 |

### The whole of `@[logic] def`

The last three columns are sums of phases, and only `ctx_flat` differs between them. The first is production's own command, timed separately as a check on the sum.

| Case | Production's command | Sum, production | Sum, with the list | Sum, without it |
| --- | --- | --- | --- | --- |
| `right 8` | 513 (386–651) | 534 (433–591) | 169 (157–219) | 205 (148–259) |
| `right 16` | 1515 (1133–1651) | 1285 (1162–1630) | 334 (258–429) | 323 (240–401) |
| `right 32` | 5493 (4766–6993) | 5528 (4786–6383) | 783 (673–851) | 736 (517–1125) |
| `full 4` | 1244 (992–1527) | 1279 (1069–1501) | 338 (247–406) | 323 (221–368) |
| `full 5` | 6056 (4621–6431) | 5543 (4455–6123) | 684 (624–802) | 586 (524–680) |
| `full 6` | 13481 (11185–17602) | 14966 (11241–16532) | 1548 (1225–1782) | 1219 (1044–1671) |
| `share 8` | 2196 (1670–2510) | 1952 (1699–2443) | 1528 (1420–2182) | 1717 (1328–2139) |
| `share 10` | 8579 (6678–9420) | 8032 (6532–9025) | 8154 (5956–9225) | 7945 (5681–8885) |
| `share 12` (one run) | 30996 | 36547 | 37965 | 31619 |

**The control behaves as it should.** The queries with shared values have few sites. Their `ctx_flat` gets faster by the same factor, but the total for `share 10` and `share 12` doesn't change beyond the noise. Their time is in the proofs that are built once for each use of a shared value. That is the subject of I25.

## 6. Did the cost move elsewhere?

**Some of it moved to the kernel, and it is small.** On `right 32` the kernel's part of `ctx_flat` rises from 23 ms to 105 ms with the list and 55 ms without it. On `full 6` it is 319 ms and 189 ms, against 107 ms for production's proof without a limit. It grows with the square of the number of sites, because looking up site `m` in the generated function takes `m` steps.

The other phases show no change beyond the noise:

| Case | Route | The proof of `typed` | `wellTyped_iff_raw` and records | `#logic_follows` afterwards |
| --- | --- | --- | --- | --- |
| `right 32` | production, list, values | 224, 260, 245 | 5.1, 5.0, 4.9 | 218, 234, 225 |
| `full 6` | production, list, values | 459, 501, 401 | 9.6, 5.2, 4.2 | 421, 326, 364 |
| `share 8` | production, list, values | 602, 630, 725 | 4.9, 4.6, 4.4 | 756, 832, 763 |

`full 6` differs in the second column because production proves `wellTyped_iff_raw` there by the scoped theorem.

The trial gives the proof straight to the kernel, as `theorem` does after elaboration. If it went through `addGenTheorem`, `Meta` would check it as well. That takes 179 ms on `right 32` and 504 ms on `full 6`, with the list.

**Sizes**, as nodes in the tree and distinct subterms. "Left behind" counts the constants below `q.ctx` and `q.ctxR` after the step.

| Case | Production's proof | With the list | Without it | Left behind, production | Left behind, trial |
| --- | --- | --- | --- | --- | --- |
| `right 8`, `share 8` | 17,157 / 1,620 | 371 / 87 | 41 / 19 | 30 | 5 |
| `right 16` | 40,661 / 3,076 | 659 / 127 | 41 / 19 | 46 | 5 |
| `right 32` | 112,245 / 7,140 | 1,235 / 207 | 41 / 19 | 78 | 5 |
| `full 4` | 37,275 / 2,873 | 623 / 122 | 41 / 19 | 44 | 5 |
| `full 5` | 106,811 / 6,841 | 1,199 / 202 | 41 / 19 | 76 | 5 |
| `full 6` | 344,187 / 19,385, without a limit | 2,351 / 362 | 41 / 19 | 140, without a limit | 5 |
| `share 10` | 22,265 / 1,948 | 443 / 97 | 41 / 19 | 34 | 5 |
| `share 12` | 27,885 / 2,300 | 515 / 107 | 41 / 19 | 38 | 5 |

## 7. The limit in production

In the family `right`, 44 sites pass and 45 fail. I found that boundary by trying, on this machine. Heartbeats count allocation and not time, so I expect the same boundary elsewhere, but it depends on the shape of the query. What follows from a failure:

- `q.ctx_flat` is absent, and no message says so.
- `q.wellTyped_iff_raw` is still there, by way of `q.good`. Its statement is the same.
- **By reading the code, not by a test:** if the query also had no goodness proof, the recorded reason would say that the context "is not flat (a data root of product type code)". For a query that only met the limit, that would be wrong.
- Raising `maxHeartbeats` helps only if it is set around the `@[logic] def` itself. Lean derives the splitter under the options that held when the match was declared.

`limited` in the test module repeats this with eight sites and a limit of 200: production's proof stops, and both versions of the trial finish.

## 8. Recommendation

1. **Replace the proof in `emitTyping` by the version without the list.** It has the smallest proof and is the fastest. The list adds nothing to the theorem. Keep the reader, which finds the bound and names the product or the call. One change would be visible: queries with many sites would have a `q.ctx_flat` that they lack today.
2. **Until then, distinguish a limit that was met from a context that isn't flat** in the recorded reason. This is a small correction and doesn't depend on the first.
3. `emitNatOnly` in `Cleap/Meta/PairGen.lean` splits the same function in the same way. The same theorem with another test should serve. I haven't tried it.

A joined table for calls isn't worth its cost now: 11 queries would gain a theorem that nothing asks for.

## 9. What is proved, what is tested and what is trusted

- **Proved for every function, list and bound**: the theorems of section 2.
- **Finite controls**: the tests of section 3, and the library's tables of section 4. That the trial agrees with production is a finding about those 951 queries, and not a theorem.
- **Estimates**: sections 5 and 6, on one virtual machine.
- **Trusted**: Lean's kernel. The reader, the list, the bound and the messages aren't trusted for the theorem. A mistake in the reader can only lose a proof, or give a wrong explanation. No proof uses native evaluation.

**Limits.** The largest query measured has 63 sites. The time for a query of several hundred sites would still grow with the square. The trial's typing phase is a copy of production's, and `compare` finds no difference in what the two leave on seven queries; a later change to production wouldn't reach the copy. I didn't measure peak memory.

**Differences from the brief.**

- The version without the list is an addition. It shows what the list itself costs.
- `right` and `full` ran nine times for each case, and `share 12` once, because one process of it takes several minutes.
- "Registration" is measured as `wellTyped_iff_raw` with the three records (section 6) and as `#logic_follows`, which registers a theorem through `addGenTheorem`.

## 10. Commands and outcomes

On `c524fd6` plus this step.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1920 jobs |
| `lake test` | passed, no violations |
| `lake exe coverage` | passed; no existing pin changed |
| `lake exe inventory` | passed after `--write` |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, with the new files added to git | passed |
| `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed |
| `python3 -m mypy --strict scripts/i26/measure.py` | passed |
| `scripts/i26/measure.py run RAW`, then `show RAW` | sections 5 and 6, `scripts/i26/results.txt` |
| `lake env lean scripts/i26/census.lean` | section 4 |

Left to CI: a build from nothing on its machine, and the integration scripts' self-tests, which this step doesn't touch.
