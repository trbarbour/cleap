# Report: step REP164 (one piece ends at the start)

29 December 2026 · Claude for Timothy Barbour · Brief REP164 of the work packages after #1379 (`TASK-LEAN-AFTER-1379.md`, #1440) · Base `792233c37b65f754441c27bf58c994f6867b4e09` (`main` with #1437) · Lean 4.36.0 · Module `Cleap/Bridge/REP164Behind.lean` · Tests `Cleap/Tests/REP164Six.lean` · Programs `scripts/rep164/` · Trace [REP164](../trace/REP164.md)

## 1. Answer

**76 of the 78 environments are settled**, for pieces of any length, and so are 3 of the other 15. The new condition is about one tree at a time and has no weights. It would have settled most of the older cases too.

| Environments with six runs, all with one value | Step REP155 | Now |
| --- | --- | --- |
| proved for pieces of any length | 6,921 | **7,000** |
| open | 93 | **14** |
| all | 7,014 | 7,014 |

**Axioms:** `propext` and `Quot.sound` at most.

For the 14 no pair is known that needs the tenth test, and no proof that there is none. Outside the proved kinds the ten tests of step REP70 stay.

## 2. The argument

Two pieces `R` and `R'` pass the nine tests, `R` ends at the start, and `R'` goes on there with the tree `D`. The ends of `D` show together what the start shows.

1. **Steps REP122 to REP155 looked at all trees that show this.** They cut the tree of the start into parts, where each part is what a run of `x₂` leaves. Weights then had to refute each of them.
2. **But `R'` doesn't know which run of `x₂` it has seen.** All runs show the same value. So `R'` goes on with the same piece `N` behind each run. `D` is the tree of this `N` behind a part of `x₂` (`Follows`), or each of its ends has read `x₁`, and then there are too many of them.
3. **This holds in the very place where `R` ends** (`rides`). It needs nothing about counts, and nothing about `R`.
4. **So `D` must have one own tree behind each run.** Behind a run that leaves the tree `q` for `x₁`, an end of `N` shows `q` if `N` hasn't read `x₁`. Where it has, `q` stands in `D` with one own part of `N` behind each leaf of `q`. The function `own` lists all own trees that fit, and `own_mem` proves that none is missing. Behind different runs they have to be the same (`common`).

In most environments no tree with too few ends passes this. An example is `lone`: there the one candidate has five ends, and no piece has such a tree.

`Free₂` is the condition for an environment, and `free_env` the theorem. Two different trees need no separate comparison here, because each of them alone is excluded. `trees` of step REP155 is settled this way, without its weights.

## 3. Coverage

`scripts/rep164/behind.py` shares no code with Lean.

| Runs of `x₂` | Environments | Settled by this condition alone | No tree with too few ends in the first place |
| --- | --- | --- | --- |
| 3 | 42 | 38 | 38 |
| 4 | 240 | 232 | 184 |
| 5 | 1,330 | 1,292 | 836 |
| 6 | 7,014 | **6,902** | 3,494 |

* Of the 112 others with six runs, older steps settle 98. 14 are left.
* Lean's interpreter computed `Free₂` for all 7,014 environments with six runs. It gives the same 112 as the program.
* `scripts/rep164/Kernel.lean` gives the kernel a proof of `Free₂` for each of the 6,902 lines. All were accepted, with `propext` and `Quot.sound` only. Three processes took about 45 minutes for it. The list isn't trusted and isn't stored.
* In a trial it refused lines for two open environments, and a line that came twice.

Of the 93 that step REP155 left open:

| What was left | Environments | Settled now |
| --- | --- | --- |
| only one piece ends at the start | 78 | **76** |
| the same tree goes on for both pieces | 10 | 0 |
| the piece that goes on ends elsewhere | 3 | 3 |
| several of these | 2 | 0 |

## 4. Examples and controls

* `lone_same`, `lone_thrice`: a piece with tosses before, between and after its reads, in an environment that step REP155 left open. An importing client runs it three times.
* `trees_free`: the control with two different trees that could go on.
* `lone_apart`: a pair that `y12` and `yy` tell apart in `lone`. So the nine tests do see a difference there.
* `lone_trees`: `lone` has a tree with too few ends. So the condition isn't true for want of one.
* `held_self`: the tree of a piece that reads `x₂` and tosses isn't refused.
* `still_open`: two of the environments that are left.

## 5. First unmet obligation

What is left has one form. All 14 environments have a tree `N` whose ends all leave the same `q`, and `q` behind each end of `N` gives what the start shows. A piece can have this tree.

| What is left | Environments |
| --- | --- |
| the same tree goes on for both pieces | 10 |
| **only one piece ends at the start** (`even` in the tests, and its mirror image) | **2** |
| both of these, or the first one and a piece that ends elsewhere | 2 |

`even` has one tree with five ends, and each of them leaves two ways to read `x₁`. One tree is no contradiction there, and neither are the counts of the whole pieces. An argument would have to follow one piece from one place to the next. Brief REP165 has the ten environments of the same form, so I take the four others up there.

I recommend no change to a procedure, command or default.

## 6. Limits

* Two fields of one bit, and a piece that gives a bit. All runs of `x₂` show one value, and `x₁` always shows the same value too (`OneFirst`).
* The limits of the 7,014 environments are those of step REP143. The theorem itself has no bound on runs or lengths.
* **Trust.** As in steps REP18 to REP155: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 7. Checks and reproduction

All with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP164Six
python3 scripts/rep164/behind.py --certificates /tmp/free.txt               a second
python3 scripts/rep164/behind.py --left                                     twenty minutes at most on four cores
REP164_FREE=/tmp/free.txt lake env lean scripts/rep164/Kernel.lean          45 minutes, split over three processes
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
