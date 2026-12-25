# Report: step I32 (which timing scripts run Lean without the project's settings)

25 December 2026 · Claude for Timothy Barbour · Brief: "I32" in `doc/TASK-LEAN-AFTER-526.md` · Scripts and tables `scripts/i32/` · Trace `doc/trace/I32.md` · Base: `996a0f864889a10246d14cf66635b5794161bcb6`, the revision that the brief fixes · Lean 4.36.0

## 1. Answer

**Nearly every script runs Lean without `backward.match.sparseCases = false`, but few results depend on it.** Our `lakefile.toml` sets that option for the library. Of the 86 files under `scripts/` and `.github/` on today's `main` that start Lean or set up a project of their own, 82 compile something, and 74 of those get Lean's default, `true`. The other eight are the two programs that the main project builds (`bench-m2.sh`, `bench-y4.sh`) and the measurements of I24, I25 and I31, which now start Lean by `lake lean`. At the base of this step it was 57 of 59.

**No recorded conclusion changes, but some recorded times do.** At the base, the option changed what is measured for six measuring scripts and one shell check:

| Script | What changes | What to do |
| --- | --- | --- |
| I24 `measure` | the time to lift programs with many sites | nothing: rerun by I25 (PR 525) |
| I26 `measure` | production's time on `ctx_flat`, and the size at which it fails | nothing: rerun by I31 (PR 544) |
| I28 `measure` | one count, 7,940 and not 8,696; and the time of its old proof with 64 calls, 62 s and not 94 s | nothing: rerun by its owner, not landed yet |
| REP2 and REP6 `measure` | the time to generate a query with many sites: up to a quarter less with our setting | nothing necessary; a rerun at will |
| M13 `kernel.py` | two case splits, each evaluated once | nothing |
| CI check `060-E5-registration` | extra errors in a test that must fail anyway | nothing for time; see section 6 |

**The minimal rerun list is empty now.** It had one entry, I28, and its owner has rerun it. One script's project couldn't be run here (section 5).

**For new scripts:** start Lean at the root with `lake lean FILE`, and not with `lake env lean FILE`. In a project under `scripts/`, put the option in its own `lakefile.toml`.

## 2. What the option does

Lean compiles a `match` to calls of `casesOn`. If the `match` has an alternative for "all the rest", then with `true` Lean writes a shorter split, `_sparseCasesOn_1`. Its correctness uses `propext`, which is why step I17 turned it off. The option doesn't exist in Lean 4.25, so our older timings can't depend on it.

`probe.lean` defines seven small functions and reports how Lean compiled each. This is the result under both settings:

| Match | `true` (Lean's default) | `false` (ours) |
| --- | --- | --- |
| three of six constructors, then the rest | sparse, `propext` | full, no axiom |
| two arguments, then the rest | sparse, `propext` | full, no axiom |
| a table of paths, like a generated `ctxR` | sparse, `propext` | full, no axiom |
| every constructor named | full, no axiom | the same |
| a table of numbers; `0` and `n + 1`; texts | full | the same |

So the option matters in two cases only: a script **compiles** a match of one of the first three shapes, or it runs a tactic such as `split` that makes such a match. Reading finished library modules isn't affected.

## 3. Which command gives which setting

`probe.py` puts the probe into a copy of each project's own configuration and starts Lean as the scripts do. `settings.tsv` has all 36 trials.

| Command | Where | Setting |
| --- | --- | --- |
| `lake build` | root | **`false`** |
| `lake lean FILE` | root | **`false`** |
| `lake env lean FILE`, also with `--run`, with `-j1 -M …`, or on a library module's own file | root | `true` |
| `lean FILE` | root | `true` |
| `lake build`, `lake env lean FILE`, `lake lean FILE` | the projects under `scripts/`, whose lakefiles don't set it | `true` |

The projects are `m13` to `m17`, `m21` to `m24`, `m27`, `rep4`, `nat-recursion` and `conservativity`. I tried `lake env lean` in all but the last two, and `lake lean` in `m17` only.

**Controls with the opposite setting:**

- `lake env lean -Dbackward.match.sparseCases=false FILE` gives `false`, and so does `set_option` in the file.
- `lake lean` with `set_option … true` in the file gives `true`.
- `lake lean FILE -- -Dbackward.match.sparseCases=true` still gives **`false`**. The lakefile wins, without a message, so this can't be used for a comparison.

## 4. What changes in each script

`drivers.py` runs 41 cases twice, with the option as the only difference. After each script it lists the constants that the script left, how they were compiled, and their axioms. This part of the comparison doesn't look at time. Numbers are "changed of all" for the constants that the script measures, at a small size.

| Case | Compiled otherwise | Other axioms |
| --- | --- | --- |
| I24 `right 4`, `share 4` | 7 of 18 | 3 of 18 |
| I24 `numeral 3` | 8 of 26 | 4 of 26 |
| I28 `sites 16` | 7 of 16 | 3 of 16 |
| REP2 | 132 of 324 | 56 of 324 |
| REP6 | 82 of 539 | 38 of 539 |
| M13, the kernel's text | 1 of 2 | 1 of 2 |
| M17 replay; V30; M19 | 0 of 1,508; 0 of 80; 0 of 72 | the same |
| M23 and M25 replays; V32 | 0 of 1,477; 0 of 8; 0 of 80 | the same |
| M14, M16, M17, M22, the kernel's text | 0 of 1, 1, 1, 2 | the same |
| M24 and M27, the kernel's text | one split, in the timed expression itself | none |
| I24, I26 and I31 censuses, I28 `library`, M16 clients, V34 `uses` | they leave no constant to compare | |

The changes are where section 2 says: the table of sites `q.ctxR` and what rests on it, such as `ctx_flat`. With our setting none of the 26 cases of this kind has a sparse split.

**Programs** are compared as C code. REP4, REP5, REP9 and REP18 are identical. REP16, which measures no time, and the ten M programs aren't: the order of some tests differs. Their timed functions are mostly library code, which Lake compiles with our setting in any case. I built all ten both ways and ran one part of each five times with each setting, in turn, one process at a time and with nothing else running. All answers were identical. The processor times overlap for every program, and so do the times that the programs print:

| Program, part | `true`, s | `false`, s |
| --- | --- | --- |
| M13 `sums A` | 12.3 (12.1–12.6) | 12.2 (12.1–12.8) |
| M14 `find A 0 10000` | 2.5 (2.5–2.7) | 2.6 (2.5–2.7) |
| M15 `base A 0 2500` | 5.5 (4.4–6.3) | 4.5 (4.4–5.5) |
| M16 `root A 0 4` | 5.8 (5.0–6.1) | 5.4 (4.9–6.0) |
| M17 `value A 0 5000` | 27.3 (24.6–29.0) | 25.2 (24.2–28.1) |
| M21 `seek`, all | 0.30 (0.29–0.31) | 0.34 (0.29–0.42) |
| M22 `guards A 0 10000` | 2.6 (2.5–3.4) | 2.7 (2.4–3.4) |
| M23 `any` | 0.54 (0.53–0.55) | 0.54 (0.53–0.55) |
| M24 `guards E 0 400` | 1.6 (1.6–1.8) | 1.7 (1.6–2.3) |
| M27 `0 400` | 1.5 (1.4–2.3) | 1.4 (1.4–1.6) |

**By hand, both ways:**

- M15 and M21 replays: 842 and 48 theorems, none compiled otherwise. The kernel's time in four runs each, in turn: M15 26.0 to 28.3 s against 26.0 to 27.6 s, M21 1.46 to 1.58 s against 1.48 to 1.57 s.
- V31's and V32's `stale.sh`: the same output. V34's `matrix.sh`, with its `orders.sh`: the same answers.
- `stub-cost.sh`: one split, in the type's own lift, which isn't timed.

`drivers.tsv` has a line for each of the 86 files, with the evidence. "By text" there means that I read the file and didn't run it both ways.

## 5. The scripts that measure something affected

**I24.** With the option the typing proof of a program with many sites takes about half as long. PR 525 has the new timings, by its owner. My comparison confirms what its correction says: sizes and the census are unaffected.

**I26.** At `right 4` the proof that it measures is taken back inside the script, so the census can't see it. The sizes that the script prints do differ, such as 944 nodes against 1,124 for the constants that the context uses. PR 544 corrects the timings and the limit, 60 sites and not 45.

**I28.** Its owner has rerun every case with our setting (a correction to REPORT-I28 that hasn't landed yet). No conclusion of that report changes, but two figures do. The old proof adds 7,940 other constants to the library and not 8,696. With 64 calls it takes 62 s and not 94 s, and the trial 3.2 s and not 3.7 s, so the gain is about 20 times and not 25.

**Heartbeats don't show such a difference.** The first version of this report compared I28 by heartbeats, found at most 2%, and concluded that both proofs change alike. That is true of heartbeats and false of time:

| Case | Heartbeats, old proof, `true` / `false` | Heartbeats, trial, `true` / `false` |
| --- | --- | --- |
| `sites 64` | 30.73 M / 30.20 M | 12.24 M / 12.05 M |
| `calls 16` | 10.91 M / 10.79 M | 2.66 M / 2.63 M |
| `calls 64` (its owner's runs) | 196.4 M / 194.4 M | 40.8 M / 40.4 M |

At `calls 64` the owner's old proof took 88 and 90 s in two more runs with `true`, and 57 to 63 s in three with `false`. So every statement about time in this report now rests on times.

**REP2 and REP6.** I ran both scripts three times with each setting, in turn and with nothing else running. Medians, with the least and the greatest in brackets:

| REP2, time to generate | `true` | `false` |
| --- | --- | --- |
| `right 32` | 3.99 s (3.89–4.24) | 3.21 s (2.91–3.28) |
| `full 4` | 0.91 s (0.91–0.97) | 0.71 s (0.71–0.73) |
| `full 5` | 3.68 s (3.60–3.70) | 2.81 s (2.77–3.26) |
| `full 6` | 9.72 s (9.34–11.15) | 9.38 s (9.25–9.72) |
| `share 12` | 26.6 s (25.5–29.6) | 25.7 s (25.7–26.9) |

With many sites, generation takes about a fifth to a quarter less with our setting, as in I24. `full 6` shows no clear difference. For shared bindings there is none, and none in REP6's (`share 10`: 11.0 against 10.7 s). REP6's queries with up to 16 choices had lower medians too, by 10 to 30%, but their ranges overlap.

The proofs have the same size under both settings. **The kernel's time can differ a little all the same**, because the kernel computes with the generated tables: for `full 6` 60.8 ms (59.8–61.2) against 53.7 ms (53.7–58.5). Most of the other kernel and command times overlap, in both directions. With three runs of so many cases I can't tell differences of this size from chance. The findings of both reports are about growth: generation doubles with each shared binding, and the kernel's time hardly grows. Both hold under both settings.

**M13.** Two of the seven expressions that `kernel.py` times contain a sparse split. I timed all seven on eight systems, twice with each setting, in turn. The differences go both ways and are no greater in those two than in the five without a split. For example, for `A:12380` the `search` took 416 and 329 ms with `true`, and 513 and 335 ms with `false`.

**M24 and M27.** Their `kernel.py` times one `match` with an alternative for the rest, evaluated once around a whole elimination. That is the shape of M13's `search`, where I saw no difference, so I didn't time these two again.

**Unknown: `conservativity`.** Its programs need Lean 4.37.1, which I can't download here. By its text only the programs that judge are affected, and not the fixtures that they judge. `nat-recursion` is for 4.37.1 too, but it builds with 4.36.0, and there no fixture has a sparse split.

**Timings by hand in reports.** REPORT-G16 section 5 compares two versions of a file by `lake env lean`, 36.4 s and 33.6 s, both under the same setting. It concludes "within noise", which stands. The timings by hand in E9 and E12 are from Lean 4.25.

## 6. A finding beside the task

The check C3 in `scripts/checks.d/060-E5-registration.sh` copies a file, removes one fixture, and requires that Lean refuses the copy. **Under `lake env lean` Lean refuses the unmodified copy too**, with 57 errors against 58, and it does so with our setting as well. So the test of the exit code can't fail. The check still works, because it also looks for the message that names the missing fixture. That message is absent from the unmodified copy and present in the other. I changed nothing, since CI is outside this step. I didn't look at C3b in the same way.

## 7. Newer scripts

This step was measured at its base and brought up to date with `main` at `2cd5f18a`. The 24 files added there since have their lines in `drivers.tsv`, and sections 1, 3 and 4 include them. Two things follow for later scripts:

- Nothing makes a new script use our setting. Of the 24, only the measurements of I25 and I31 do.
- `inventory.py --ref REF` names the scripts of another commit that have no line. Today that is one project in PR 572 (M26) and two scripts in PR 574 (V35). I didn't run those.

`inventory.py` recognises commands by their text. A script that puts its command together in another way is missed.

## 8. To repeat it

```
lake build && lake test
python3 scripts/i32/probe.py --check          # section 3, three minutes
python3 scripts/i32/inventory.py              # the table, and its check against the tree
python3 scripts/i32/drivers.py run DIR        # section 4, up to half an hour
python3 scripts/i32/drivers.py show DIR
```

The times in sections 4 and 5 come from the scripts themselves, started by `lake env lean -Dbackward.match.sparseCases=true` and `=false` in turn, on four cores. For the programs I used copies of the projects whose lakefiles set the option to one value and to the other. The recorded output is in the project's files, `i32/times.tar.gz`, and not in the repository.

Nothing in CI runs these scripts, and the step changes no other file.

