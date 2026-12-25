# Report: step I31 (where kernel time goes when checking many site values)

24 December 2026 · Claude for Timothy Barbour · Brief: "I31" in `doc/TASK-LEAN-PARALLEL-501.md` · Theory `Cleap/Bridge/I31Walk.lean` · Writer `Cleap/Bridge/I31Emit.lean` · Tests `Cleap/Tests/I31WalkTests.lean` · Measurements `scripts/i31/` · Trace `doc/trace/I31.md` · Base: `fc3044219e04c35b14e88c5f5226a5a1c39301d9`, the revision that the brief fixes · Lean 4.36.0

## 1. Answer

**The kernel's time goes into reading the generated function again and again from its start.** The proofs of step I26 evaluate it once or twice for every site. One reading at 64 sites costs 0.6 ms before the first test, because the kernel copies the whole match with all its alternatives, and up to 0.6 ms more for the tests on the way. Both grow with the number of sites, so all readings together grow with its square. A third of the time goes into a single premise: that nothing is read past the bound.

**One walk along the function avoids the repetition.** The number of the site stays unknown, and the proof follows the generated chain of tests once. The kernel's time then grows about in proportion to the sites.

| 64 sites | The walk | By values (I26) | By the list (I26) |
| --- | --- | --- | --- |
| Kernel, sites 0 to 63 | 14.0 ms | 166 ms | 320 ms |
| Kernel, sites 0, 4, 8 and so on | 14.0 ms | 725 ms | 1508 ms |
| Tests that the kernel decides, sites 0 to 63 | 1 | 2,144 | 2,144 |

The walk was faster at every size that I measured from 8 sites on. The theorem has the same statement and the same axioms, and no declaration is added besides it.

**The savings don't justify more complexity today.** No query in the library has more than 18 sites, and over all 1,046 flat contexts of the library the two proofs differ by a small part of a second (section 5). If production changes at all, the proof by values is enough, and the walk is the tested next step for queries with a hundred sites or for numbers with large gaps (section 6). I changed no production code.

**A correction to my report on I26.** Its timings, and so its limit of 44 sites, came from runs without one of this project's compiler options. With the option, production's proof takes about 2.2 to 3.0 s on `right 32`, and not 4.9 s, and it fails from 60 sites on, and not from 45. The conclusions stand. Section 7 has the details, and REPORT-I26 now says so at its top.

## 2. The walk

Lean compiles the `match` of a generated `q.ctxR` to a chain: `if n = first site then … else if n = second site then … else none`. The theorem has two premises about the function `f` itself:

```lean
theorem flat_of_walk {f : List Nat → Option Site} (nil : Flat (f [])) (cons : ∀ m r, Flat (f (m :: r))) :
    FlatCtx (fun p => f p.reverse)
```

`cons` is about **every** path, so it includes the default, and no bound on the numbers is needed. It is proved by one application of `walk_test` for each test of the chain:

| Lemma | It says | Axioms |
| --- | --- | --- |
| `walk_test` | if both outcomes of a test give no product, neither does the test | none |
| `walk_site` | where the test holds, the compiled match hands on the site's value unchanged | none |
| `walk_rest` | a value is flat for the end of the path and for a longer path, so for every rest | none |
| `flat_of_walk` | the two premises give a flat context | none |
| `not_flat_of_site` | a path that has a product proves that the context is **not** flat | none |

**The connection to the generated function is checked by the kernel.** The proof talks about the chain, and the theorem about `q.ctxR`. The kernel unfolds `q.ctxR` once and compares. There is no separate table that could agree by accident.

Sites with the same value share one proof, because a query has only a few different values.

## 3. Where the time goes

**Conditions.** Four virtual cores, Intel Xeon, on 24 December, with nothing else of mine running. Each case ran in three new processes, each with one cold run and two warm ones, so nine runs. Production's proof ran once in each process. Tables give the median in milliseconds, with the least and the greatest in brackets. The timeout was 600 s for each process, and none reached it. The project's compiler options were on (section 7). `scripts/i31/results.txt` has every phase, with cold and warm apart. "Kernel" is the kernel's check of the finished proof.

`dense` has the sites 0 to k - 1 in order, `permuted` has them in another order, and `sparse` has the sites 0, 4, 8 and so on. `right` is the generated query of steps I24 and I26. The first three have a choice, a number and a Boolean in turn.

| Case | The walk | By values (I26) | By the list (I26) |
| --- | --- | --- | --- |
| `dense 8` | 1.8 (1.4–2.7) | 3.8 (3.2–5.4) | 6.7 (4.7–8.9) |
| `dense 16` | 3.0 (2.2–5.1) | 10.3 (7.1–16.0) | 17.6 (14.9–26.1) |
| `dense 32` | 6.3 (5.0–9.6) | 36.3 (30.4–50.3) | 65.1 (55.5–91.8) |
| `dense 64` | 14.0 (9.6–20.1) | 166 (117–212) | 320 (195–360) |
| `dense 128` | 48.7 (27.3–59.4) | 667 (546–1160) | 1336 (1011–1838) |
| `permuted 8` | 1.7 (1.4–2.7) | 3.6 (2.7–7.6) | 6.6 (5.4–8.6) |
| `permuted 16` | 3.1 (2.2–4.1) | 9.9 (7.1–14.6) | 17.8 (13.7–21.8) |
| `permuted 32` | 6.4 (5.3–8.8) | 36.4 (32.0–52.0) | 65.3 (44.1–86.8) |
| `permuted 64` | 13.7 (12.4–24.5) | 147 (137–218) | 255 (203–377) |
| `sparse 8` | 1.8 (1.4–3.0) | 10.1 (7.7–15.2) | 20.9 (17.2–25.2) |
| `sparse 16` | 3.1 (2.2–4.1) | 40.1 (29.1–61.9) | 79.9 (60.4–145) |
| `sparse 32` | 6.0 (4.6–7.8) | 164 (155–254) | 334 (281–512) |
| `sparse 64` | 14.0 (10.1–20.1) | 725 (653–909) | 1508 (1439–2347) |
| `right 8` | 1.6 (1.3–2.3) | 3.4 (3.2–4.9) | 6.0 (4.5–9.2) |
| `right 16` | 2.6 (2.2–3.8) | 7.8 (7.3–16.9) | 16.9 (14.5–22.8) |
| `right 32` | 5.9 (4.3–7.8) | 37.9 (28.0–55.6) | 69.4 (50.9–86.9) |
| `right 64` | 12.4 (10.4–18.3) | 141 (109–177) | 225 (184–354) |

**Order makes no difference.** `permuted` is like `dense`. **Gaps do**, for the two older proofs: they look at every number below the bound, whether or not it has a site. For the walk `sparse` is like `dense`.

### One reading of the function

| Case | At the first alternative | At the last | Past every site |
| --- | --- | --- | --- |
| `dense 8` | 0.12 (0.09–0.20) | 0.17 (0.12–0.27) | 0.96 (0.67–1.3) |
| `dense 16` | 0.17 (0.13–0.25) | 0.27 (0.21–0.42) | 2.6 (2.0–4.9) |
| `dense 32` | 0.28 (0.23–0.49) | 0.65 (0.41–1.1) | 11.0 (7.3–15.4) |
| `dense 64` | 0.60 (0.45–0.84) | 1.2 (0.96–1.8) | 45.3 (35.8–64.1) |
| `dense 128` | 1.1 (0.99–1.8) | 2.5 (2.2–4.2) | 239 (179–278) |
| `sparse 64` | 0.51 (0.37–0.87) | 1.1 (0.77–1.9) | 183 (161–262) |

- **The first column is the cost of opening the match.** The first alternative needs one test, and yet the time grows with the size of the table. The kernel puts the arguments into the body of the match, and that body holds every alternative.
- **The difference between the first two columns is the tests**: about 10 µs each at 64 sites.
- **The third column is the surprise.** One reading for an unknown number `k + bound` costs at 64 sites as much as about fifty ordinary ones. The kernel can't use its fast arithmetic on an unknown number, and I infer that it takes the number apart one successor at a time for each site. The evidence is that `sparse 64` makes as many tests as `dense 64`, with numbers four times as large, and takes four times as long.

### The premises of the proof by values

Each premise is checked alone here.

| Case | Sites, by values | Longer paths | Past the bound | All premises at once |
| --- | --- | --- | --- | --- |
| `dense 8` | 1.6 | 1.2 | 1.2 | 3.8 |
| `dense 16` | 3.5 | 3.2 | 2.7 | 10.3 |
| `dense 32` | 11.0 | 10.8 | 10.4 | 36.3 |
| `dense 64` | 52.1 | 65.3 | 55.1 | 166 |
| `dense 128` | 207 | 218 | 194 | 667 |
| `sparse 64` | 275 | 280 | 183 | 725 |
| `right 64` | 45.0 | 42.2 | 43.4 | 141 |

The kernel remembers some results within one proof: it decides each test once for the first two premises together, which is why there are 2,144 tests at 64 sites (64 · 65 / 2 for the sites and 64 past the bound) and not twice as many. That saves little, since the parts add up to the whole. The proof by the list also evaluates the list at every number, so its first premise costs about three times as much.

### The walk's own time

Checking the chain alone, without comparing it with the function, takes as long as the whole proof. So the comparison costs next to nothing, and the time is in the steps themselves: about 0.2 ms for each site. From 64 to 128 sites the median grows by more than the factor of two that the kernel's counts show, 3.5 against 2.0. I haven't explained that.

### Counts that don't depend on the machine

| Case | Heartbeats, walk | Heartbeats, values | Heartbeats, list | Definitions unfolded: walk, values, list |
| --- | --- | --- | --- | --- |
| `dense 8` | 11,831 | 26,863 | 47,862 | 193, 1,093, 1,773 |
| `dense 16` | 20,090 | 78,230 | 134,234 | 297, 3,094, 5,014 |
| `dense 32` | 36,712 | 259,883 | 436,782 | 505, 9,977, 16,297 |
| `dense 64` | 70,301 | 938,830 | 1,561,036 | 921, 35,262, 58,062 |
| `dense 128` | 138,156 | 3,559,333 | 5,886,260 | 1,753, 131,913, 218,393 |
| `sparse 64` | 70,301 | 4,281,312 | 8,173,654 | 921, 187,596, 333,625 |

Lean's default limit is 200,000,000 on this scale, so none of the three proofs comes near it. Twice the sites give twice the heartbeats for the walk, and four times for the other two.

## 4. Did the cost move elsewhere?

The whole command that declares `q.ctx_flat`:

| Case | The walk | By values | By the list | Production's proof |
| --- | --- | --- | --- | --- |
| `dense 32` | 10.3 (8.5–18.8) | 37.5 (33.7–61.3) | 67.6 (51.7–117) | 2169 (2107–3927) |
| `dense 64` | 21.0 (15.1–30.5) | 144 (108–219) | 249 (186–368) | **fails** after 9888 (7808–10022) |
| `dense 128` | 66.6 (36.6–78.5) | 736 (570–1192) | 1287 (995–1857) | **fails** after 8670 (6662–10895) |
| `permuted 32` | 10.7 (8.6–16.4) | 37.7 (27.2–53.9) | 61.0 (46.4–81.4) | 2129 (2026–2359) |
| `permuted 64` | 19.5 (18.4–30.0) | 145 (111–248) | 244 (185–393) | **fails** after 8976 (6574–11972) |
| `sparse 32` | 10.2 (7.9–12.2) | 163 (140–201) | 321 (301–527) | 2602 (1841–3371) |
| `sparse 64` | 18.7 (15.0–33.7) | 774 (689–1062) | 1727 (1221–2068) | **fails** after 8544 (8005–10114) |
| `right 32` | 9.6 (8.0–18.2) | 38.3 (29.4–56.6) | 59.6 (50.3–79.5) | 2213 (2054–2477) |
| `right 64` | 18.5 (14.6–27.0) | 161 (113–233) | 227 (213–322) | **fails** after 7323 (7150–10623) |

- **Writing the proof** takes 3.8 ms at 64 sites for the walk, against 0.9 ms for reading the table and writing the proof by values. That is counted in the command above.
- **The proof is larger.** At 64 sites it has 3,106 distinct subterms, against 19 by values and 372 by the list. They grow in proportion to the sites. Written out without sharing it would have 368,041 nodes, and that grows with the square, because each step repeats the rest of the chain. A tool that lost the sharing would pay for it. The kernel and the compiled files keep it.
- **Declarations.** Each of the three proofs adds the theorem and nothing else. The lemmas are declared once, in one module.

Production's proof meets Lean's limit at 64 and 128 sites, and leaves no theorem.

## 5. What is accepted and what is refused

**An unsuccessful attempt is never reported as "not flat".** `decideFlat` has five answers. Two carry a proof that the kernel accepted: flat, and not flat. The other three are "not read", "refused by the kernel" and "stopped by a limit".

| Case in the brief | Test | Answer |
| --- | --- | --- |
| A product at each end | `first`, `last`, and the generated `product1` | **not flat, proved**, with the site |
| Boolean data | `free1`, and a site of `mixed` and `flat3` | flat, proved |
| An omitted final site | a proof written for `flat3` or `last` without its last site | refused by the kernel, also with the right function's name put into it. By values, a bound that leaves out the site is refused too |
| A conflicting duplicate | two alternatives for site 0 | Lean refuses the definition, so the walk never meets one. In a separate list, step I26's tests cover it |
| A wrong reversed path | `flat3.unreversed`; `deep_wrong_path` | the proof is refused for a context without the reversal; the witness `[0, 1]` finds nothing where `[1, 0]` finds the product |
| A default that is a product | `badDefault` | refused by the kernel. `badDefault_not_flat` proves separately that it isn't flat |
| A call | `calls1`, `calls` | not read, and the callee is named |
| A limit | `eight` with a limit of 1 | stopped; the same proof is accepted without the limit |

The statement and the axioms equal production's on seven functions (`declared`). An injected failure after the declaration leaves nothing behind, and so does a refused proof. A new attempt under the same name succeeds (`failThenRetry`).

**Every generated context in the library**, by `scripts/i31/census.lean`:

| Contexts | Production | The walk |
| --- | --- | --- |
| 752 | has `q.ctx_flat` | flat, proved, with the same axioms |
| 294 | has none, for the most part because it never tries on functions and untyped queries | flat, proved |
| 203 | has none | **not flat, proved** |
| 99 | has none | no proof: it calls another definition |
| 38 | has none | no proof: it calls itself |

For the 1,046 flat contexts together the kernel takes 0.47 s by the walk and 0.60 s by values. The walk was slower on 163 of them, in single runs of a fraction of a millisecond each. (The figures include this step's own test module.)

## 6. Is it worth its complexity?

| | By values (I26) | The walk |
| --- | --- | --- |
| Code that writes the proof | one line, and a reader that finds the bound | about 50 lines |
| It depends on | the kernel's evaluation of the function | the form to which Lean compiles this match |
| If Lean changes that form | nothing changes | the writer refuses by name, or the kernel refuses |
| Numbers with gaps | costs grow with the largest number | no effect |
| Saving at 32, 64 and 128 sites | | 0.03 s, 0.15 s, 0.6 s for each definition |

**Recommendation.** Use the proof by values if Tim adopts one of these for production. A definition with 64 sites takes about a second in its other phases (REPORT-I26, section 5), so the walk would save roughly a tenth of the command there, and nothing that one could notice below. If queries with a hundred sites or more become ordinary, the walk is ready.

A cheaper improvement of the proof by values is possible: about a third of its time is the premise past the bound, which is one step of a walk. I haven't tried a mixture.

## 7. The compiler option, and the correction to I26

`lakefile.toml` sets `backward.match.sparseCases = false` for this project. Lean then compiles these matches with `List.casesOn`, and otherwise with an auxiliary definition for each match. `lake build` and `lake lean` apply the option, and `lake env lean` doesn't. The measuring scripts of I24 and I26 use `lake env lean`.

I noticed it because the pinned axioms in the test module differed between the two: without the option, the generated function itself depends on `propext`. I had already timed I31 without the option. I discarded those timings and ran all of them again.

What I ran again for I26, in one process each, with the option:

| | REPORT-I26 | With the project's option |
| --- | --- | --- |
| Production's `ctx_flat`, `right 32` | 4.9 s | 2.2 to 3.0 s (3 runs) |
| Production's `ctx_flat`, `full 5` | 5.0 s | 2.3 to 3.2 s (3 runs) |
| Production's `ctx_flat`, `full 6` (63 sites) | fails after 13.8 s | fails after 8.6 s (1 run) |
| The same without a limit | 31.9 s | 14.6 s (1 run) |
| `right`: the last size that production proves | 44 sites | 59 sites |
| I26's two proofs, `right 32` | 0.11 s and 0.06 s | 0.07 to 0.14 s and 0.04 to 0.06 s (3 runs) |

I26's theorems, tests and census aren't affected: the first two are built by Lake, and the census reads the built library. **REPORT-I24 has the same fault in its timings of `@[logic] def`**, and other steps' scripts that run `lake env lean` may have it where they define functions by a match. I haven't repeated those.

The walk reads both forms (`otherForm` in the tests).

## 8. What is proved, tested and trusted

- **Proved for every function**: the five theorems of section 2.
- **Finite controls**: the tests of section 5 and the library's contexts.
- **Estimates**: all times, on one virtual machine, where single runs of a case differ by up to a factor of about two. The counts of heartbeats, unfoldings and subterms are exact, and the same in every run apart from a few heartbeats.
- **Trusted**: Lean's kernel. The writer isn't trusted: a mistake there loses a proof, and can't produce a wrong one. No proof uses native evaluation.

**Limits.** Contexts with calls aren't covered. The largest table measured has 128 sites. I didn't measure peak memory, or the time of `Meta.check` on the walk's proof, which production doesn't call for this theorem.

**Differences from the brief.** The table with 128 sites, the census and the generated `right` family are additions. I also added a correction to `doc/reports/REPORT-I26.md`, a file of my earlier step, because its figures mislead. Nothing from I28 or I25 was read or used.

## 9. Commands and outcomes

On `fc30442` plus this step.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1974 jobs |
| `lake test` | passed, no violations |
| `lake exe coverage` | passed after `--repin`, which added the pins of the new test module and changed no other |
| `lake exe inventory` | passed after `--write` |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, with the new files added to git | passed |
| `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c`, `d` | passed |
| `python3 -m mypy --strict scripts/i31/measure.py` | passed |
| `scripts/i31/measure.py run RAW`, then `show RAW` | sections 3 and 4, `scripts/i31/results.txt` |
| `lake env lean scripts/i31/census.lean` | section 5 |

Left to CI: a build from nothing on its machine.
