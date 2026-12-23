# Task brief: step I18 (modules: the interval closer as the first real client)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I13-I14-I15-V24-P23-A9-G14-M8.md` (section 1), `doc/reports/REPORT-I15.md`, `doc/TASK-MODULES.md`, and `doc/DESIGN.md` L25, L26

**Near the root:** in part. `KicsLean/RefSolver.lean`, `IntervalCloser.lean` and the files above them. **After stage A of step I17.**

## Goal and scope

Tim asked for the migration to go on after the upgrade. The review asks for a destination: one client that proves something of its own and needs the fewest further conversions, and one of its dependencies on hidden arithmetic replaced by a law.

**The destination is `IntervalCloser`, by way of `RefSolver`.** By their import lines both stand above 46 files that aren’t modules. By what they use, they stand above two that already are, `Linear` and `Solver`, and four small declarations.

Parts, in stop order:

- **I18.1** The four declarations move down, and the import lines say what is used.
- **I18.2** `RefSolver` becomes a module.
- **I18.3** `IntervalCloser` becomes a module, with a law in the place of an unfolded checker.
- **I18.4** `IntervalRefine` and `ExtremalCloser`, in the same way.
- **I18.5** The closure table for the next destination.

You may edit the files named, `Constrained`, `ExactStore` and `SolverProgress` for the moves, their clients’ import lines, `Cleap/Tests/I15Client.lean`, and new files.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run on 4.25.0 at `7af40ee`: for each constant of a file, the closure of everything that its type and its value use, and the files where that is declared.

| File | Files of ours that its constants reach | Own constants that reach beyond the arithmetic and the two closers |
| --- | --- | --- |
| `IntervalCloser` | `Linear`, `Solver`, `RefSolver` | none of 69 |
| `RefSolver` | the first two, and `Constrained`, `ExactStore`, `SolverProgress` | 10 of 193 |
| `IntervalRefine` | those of `IntervalCloser`, and `Constrained` | 6 of 73 |
| `ExtremalCloser` | the arithmetic, the closers and `IntervalRefine` | none that aren’t `IntervalRefine`’s |
| `AtomTheory` | twelve files, among them `Search`, `Meaning`, `WellScoped`, `Unification`, `Equality`, `Sorts` | 64 of 82 |

What `RefSolver` takes from the three files: `Progress`, `Leaf.modelOf`, `atomsWithin` and `models_congr`. Their own closures are `Linear` and `Solver`. So the group `Core`, `Order`, `Lifted`, `Search` isn’t on this road. It is on the road to `AtomTheory`.

**What this reading can’t see:** a notation, an attribute, an instance found and then erased, a tactic, and a name that a file only mentions. The compiler has the last word. **Not run:** any conversion of these files.

`REPORT-I15` section 5 lists what the two files unfold that is hidden now: `combine`, `checkClose`, `splitAtoms`, `addC` and `Lin`’s arithmetic.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| N1 | Where the four go | `Progress` and `Leaf.modelOf` say what a solver’s verdict means, and go to `Solver`. `atomsWithin` and `models_congr` go to `Linear`. Names stay. If a proof needs more, a small file between is better than a larger `Solver`. |
| N2 | Import lines | First the true ones, before any conversion: that part is worth landing alone, and says at once how many files stop being rebuilt. The edges that go are entered in `scripts/import-bounds.txt`. |
| N3 | A law and not a body | For each hidden name that a proof unfolds, ask what the client wants to know. The candidates are the value of a combination under an environment, and that an accepted closing certificate leaves no model. Expose a body only for a client that must compute with it, with the reason in the file. |
| N4 | The three questions, each with its own test | Can the client unfold it? Does the public file change when the body does? Must the client run it? |
| N5 | Workarounds of 4.25.0 | Not copied without need. After stage A an equation used only inside a proof isn’t exported. Where this is confirmed for our files, a `simp` with a definition’s name is an ordinary step again. |
| N6 | Old clients | They stay as they are, and see every body. The claim is about the converted chain and is stated so. |
| N7 | The audit | Privileged, as before. The check CH2 and the behavioural tests stay. |
| N8 | Afterwards | The next destination is chosen from a table of closures like the one above, over all files of `KicsLean`, with lines, and what each conversion would expose. `Core`, `Order`, `Lifted` and `Search` come when a client that is wanted needs them, and then in that order, followed by `Meaning`, `WellScoped` and `Agreement`. |

## Tests

| Id | Test |
| --- | --- |
| T1 | A converted client proves a theorem about the interval closer with the laws only. It can’t name a private helper or unfold a hidden body, and the message says why. |
| T2 | An edit of a hidden body in `Linear` rebuilds no converted file above it. An edit of an exposed body, and of a law’s statement, rebuilds them. Compare with a clean build. |
| T3 | The same inventory, coverage, audit verdicts and evidence as before the step, but for the moved names’ places. |
| T4 | The sets rebuilt after an edit of `Search` and of `Completeness`, before and after I18.1. |

## Acceptance criteria

1. `IntervalCloser` is a module, and one of its proofs rests on a law where it unfolded a checker.
2. No `import all`. Each exposed body has a consumer and a reason.
3. No legacy file changed its meaning for the sake of the conversion.

## Out of scope

Generators, `Cleap/` other than import lines and tests, and conversion for speed.

## What to report back

`doc/reports/REPORT-I18.md`, `doc/trace/I18.md`: the table of I18.5, the laws found, what an exposed body costs, and the next destination that you would choose.

## Appendix: the reading

```lean
import KicsLean
import Lean
open Lean
partial def clo (env : Lean.Environment) (n : Name) (seen : Std.HashSet Name) : Std.HashSet Name :=
  if seen.contains n || !(match env.getModuleIdxFor? n with | some j => (`KicsLean).isPrefixOf env.header.moduleNames[j.toNat]! | none => false) then seen else
  match env.find? n with
  | none => seen
  | some c => (c.type.getUsedConstantsAsSet.toList ++ ((c.value? (allowOpaque := true)).elim [] (·.getUsedConstantsAsSet.toList))).foldl (fun s u => clo env u s) (seen.insert n)
run_cmd
  let env ← getEnv
  let mods := fun (s : Std.HashSet Name) => (s.toList.filterMap fun n => (env.getModuleIdxFor? n).map fun j => env.header.moduleNames[j.toNat]!).eraseDups
  for m in [`KicsLean.IntervalCloser, `KicsLean.RefSolver, `KicsLean.AtomTheory,`KicsLean.IntervalRefine, `KicsLean.ExtremalCloser] do
    let some i := env.getModuleIdx? m | continue
    let mut s : Std.HashSet Name := {}
    let mut bad := #[]
    for n in env.header.moduleData[i.toNat]!.constNames do
      let c := clo env n {}
      s := c.toList.foldl (·.insert ·) s
      if (mods c).any fun x => !([`KicsLean.Linear,`KicsLean.Solver,`KicsLean.RefSolver,`KicsLean.IntervalCloser,m].contains x) then bad := bad.push n
    logInfo m!"{m} closure {mods s}; own names reaching beyond Linear/Solver/RefSolver/IntervalCloser: {bad.size} of {env.header.moduleData[i.toNat]!.constNames.size}: {bad.toList.take 40}"
  for n in [`KicsLean.Progress,`KicsLean.Linear.Leaf.modelOf,`KicsLean.Linear.atomsWithin,`KicsLean.Linear.models_congr] do logInfo m!"{n}: {mods (clo env n {})}"
```
