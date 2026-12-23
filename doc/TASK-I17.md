# Task brief: step I17 (Lean upgraded in stages: 4.36.0, then 4.37.1)

23 December 2026 · Drafted by Claude for Timothy Barbour · Carries out `doc/TASK-LEAN-4.37.1.md` (Astra), whose comparisons and controls all apply. Follows `doc/DESIGN.md` L13, D29, Q16, and a trial on a copy

**Touches everything.** Part 1 lands on 4.25.0. **From the baseline to the landing of the port no other code lands;** documentation may. Then the rest of the round.

## Goal and scope

Lean 4.37.1 is the target. A trial found one property of 4.37 that collides with a requirement, so the way there has two stages, each a pull request of its own with its own comparison:

| Stage | Version | Why it is a stage |
| --- | --- | --- |
| A | 4.36.0 | It has the changes that we want: equations needed only inside proofs aren’t exported. Its `WellFounded.fix` has no axioms. |
| B | 4.37.1 | From 4.37.0 core defines `WellFounded.fix` with `Classical.choice`, and with it every proof by `omega` depends on choice. L13 forbids that today. |

**Stage B waits for Tim’s decision** on L13 (section “Stage B”). Stage A doesn’t. The versions between aren’t stages: they serve to find the cause of a failure (`doc/TASK-LEAN-4.37.1.md`).

Parts, in stop order:

- **I17.1** What can be prepared on 4.25.0, landed there.
- **I17.2** The baseline, on that `main`.
- **I17.3** The port to 4.36.0.
- **I17.4** The report with the four comparisons.
- **I17.5** Stage B, after the decision.

You may edit any file. Only what the port needs: no new language features, no conversion to modules, no tuning.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

A copy of the repository at `7af40ee` was built with 4.36.0 and repaired as far as time allowed. All of `KicsLean` and `Cleap/Std` compile, and so do 68 of 103 files of `Cleap/Tests` and 82 of 405 of `Cleap/Bridge`. Ten files failed at the end; most of the rest wait behind two of them, `PairRec.lean:66` and `Graph.lean:553`. **What waits isn’t known to be good.** Nothing of CLeaP was built on 4.37.1. **Not run on 4.36.0:** the whole audit, the inventory, the coverage, the checks in `scripts`, the module experiment, any timing but the one below.

The trial’s patch is a map of the places and not a contribution. A script moved the pins, and it did what U8 forbids: it wrote “has no evidence” or “not typed” into seven pins that said “is monotone” or “typed”, and so hid two real faults. Whoever does the port gets the patch, and reads every pin again.

Run on 4.25.0, 4.36.0 and 4.37.1:

| Fact | 4.25.0 | 4.36.0 | 4.37.1 |
| --- | --- | --- | --- |
| Axioms of `WellFounded.fix` | none | none | choice |
| A proof by `omega` | `propext`, `Quot.sound` | the same | and choice |
| `l[2]?` on a list, a computation | none | `propext` | and choice |
| Our own structural `nth` | none | none | none |
| Constants of `Init` and `Std` that depend on choice | 17.9% | 34.8% | 49.6%; 34.4% when `WellFounded.fix` and `fixF` are counted as having no axioms |

843 lines in 128 of our files call `omega`.

**Two faults of our own that the new version brings out.** Both are repaired in the trial. Neither repair needs the new version (not run on 4.25.0):

- **Our readers see less of a body.** Lean now puts the body of a recursive definition into an auxiliary, `f._f`. The value of `T.sz` below names fifteen constants on 4.25.0 and four on 4.36.0 and 4.37.1. A generator that asks which functions `f` calls is told “none”. It didn’t fail there: it proved things in the wrong order and lost the monotonicity, the typing and the captured keys of programs with a match inside a match. Some seventy lines in `Cleap` and `Audit` ask what a constant uses. Reading through the auxiliary in twenty-two of them brought the evidence back.
- **A tactic names a hypothesis that is hidden by another.** `cleap_split_ands` looked for a hypothesis by its user’s name. Where an older one has the same name, it now rewrites the wrong one. Every mutual pair lost its monotonicity. By identity, it works.

**One test needs over six times the memory.** `t4_large` in `Cleap/Tests/ExactStore.lean`, a closed computation checked by the kernel, brings its file to 1.6 GB and 9 seconds on 4.25.0. On 4.36.0 it was stopped at 10.8 GB after 85 seconds. The cause isn’t known. The test’s own comment puts a CI runner at 8 GB, so the job would be killed there without a message.

**The audit agrees on `l[i]?`.** On 4.36.0 it refuses `Prod.L.probe` and seven instances, with the path through `List.get?Internal` to `Nat.hasNotBit` and `propext`.

**One blind spot in our own audit.** Recursion on a measure in `Nat` now compiles to `WellFounded.Nat.fix`. The structural check names the constants that it refuses, and this isn’t one of them, so it passes such a definition in silence. `AuditCycle` caught it, being a test with a known offender.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| U1 | What goes first | Everything that compiles on both versions and leaves the port smaller lands on 4.25.0: `nth` (U2), the audit’s names (U3), the instances (U4), `nomatch h` for `noConfusion h`, U3a and the tactic’s hypothesis by identity, binders not called `given`, proofs that name the definition they unfold. The port’s difference should be what the compiler forces. |
| U2 | `l[i]?` in a computation | Our own `nth`, by structural recursion, with `nth_eq : nth l i = l[i]?` for proofs, wherever generated or audited computation looks up a position (about eight places). The other way, to allow `propext` in 64 definitions, changes L13 for a convenience. |
| U3 | The structural check | Refuse `WellFounded.Nat.fix` as well, in each of the three lists; make them one list if the imports allow. Add a check that a definition by recursion on a measure, by `termination_by` on a pair, by mutual recursion on a measure and by `partial_fixpoint` is refused **by this audit on this version**. A list of names doesn’t show that it is complete, the compiled example does. |
| U3a | Who reads a body | One function answers “which constants does the body of `f` use”, and it looks through Lean’s auxiliaries. Every place that asks uses it: list them all first. It fails for an auxiliary whose form it doesn’t know. Its test has a structural recursion, a mutual one, one on a measure and one with a match in a match, and says what must be found. This lands on 4.25.0, where it finds what was found before. **An empty answer is the danger:** where a caller treats it as “calls nothing”, the brief’s T4 is what notices. |
| U4 | Core instances that use choice | One module, imported by `Core` and `Linear`, gives `BEq Int`, `LawfulBEq Int`, `LawfulBEq Nat` and the two order instances of `Int` without it, at high priority. It is compiled and tested on both versions. |
| U5 | Matches in our definitions | `backward.match.sparseCases = false` for the package, in the port. The new encoding brings `propext` into definitions. Record it as a debt: the option may go away. |
| U6 | Q16 | The marks in `Surface.lean` stay. The three comparisons of Q16 run before anything else is judged. |
| U7 | Changed pins | Each has a cause in a short list of causes, and a table counts pins by cause. `sorryAx` in a pin, a new axiom and a lost row are never “wording”. |
| U8 | A failing generator | Find the cause. A test that lost its evidence isn’t repaired by a weaker expectation. |
| U8a | `t4_large` | Find what grew, with `x = 5`, 8, 12 on both versions, before touching the test. If `nth` or the option of U5 cures it, good. The large model isn’t made smaller to get past it without a finding. |
| U9 | Warnings | The build stays free of them. Mechanical renames may be a commit of their own in the port, so that a reviewer can skip it. |
| U10 | The store | `v4` for the namespace, together in `ci.yml`, `shadow.yml`, `audit-full.yml` and `store-artifact.py`. `lean-toolchain` joins the paths of `audit-full.yml`. |
| U11 | Green first | Every red run of the port is a cold build of about half an hour. Make it green locally before it is opened. |
| U12 | Giving up | If a guarantee can’t be kept, the smallest failing example goes into the report, `main` keeps its version, and the design decides. |

## Stage B: the question for Tim, and what each answer means

Core’s functions defined by `WellFounded.fix` now carry choice, in proofs as well as in programs. `omega` uses one. The definition computes as before, and its equations are the same theorems. The axiom is inside core and not in anything we wrote, but it is a real dependency of our proofs.

| Answer | What this step does |
| --- | --- |
| Allow it there only (recommended) | Check 2 gets one named exception: a walk stops at core’s `WellFounded.fix` and `fixF` and records it. Choice by any other route still fails. The exception holds for proofs only: **a computation that reaches it is refused,** by check 1 and by check 2. A test has one proof through `fix` (accepted, recorded) and one with choice beside it (refused). The type and body of the two constants are pinned, so a later change of core reopens the question. |
| Stay on 4.36 | Stage B isn’t done. The blocking example and the condition for trying again go into `doc/CHECKS.md`, as rule 8 asks. |
| Allow choice in all proofs | L13 changes, and the exception list becomes a list for computations only. |

Until there is an answer, stage B may be tried on a copy, and nothing of it lands.

## Tests

Those of `doc/TASK-LEAN-4.37.1.md` sections 2 to 5, on each stage, and:

| Id | Test |
| --- | --- |
| T1 | U3’s four recursions, each refused by name. |
| T2 | The definitions named `.L` have no axioms, by count and by list, before and after. |
| T3 | The two mixed programs of Q16: one shared call gives 0 and 2, two calls also 1. |
| T4 | The generated evidence, program by program: none lost. The coverage’s figures agree line for line, or each difference has its cause. |
| T5 | After stage A, the experiment of step I15 with headers, and the two fixtures `leak` and `private-leak` as `doc/TASK-LEAN-4.37.1.md` section 4 says. |
| T6 | CM1 whole, on the port’s final head. |

## Acceptance criteria

1. Every required check is green on the port’s head, and CM1 ran on that commit.
2. No exception list grew, no root left the audit, no expectation was weakened. After stage A, L13 holds as it is written.
3. The report has the four comparisons, and says which of step I15’s sixteen private lemmas are no longer needed. It doesn’t remove them.
4. Timings of the two edits of step I14, before and after, on the same machine.

## Out of scope

Modules (step I18), faster proofs (step I19), and the new features of the language.

## What to report back

`doc/reports/REPORT-I17.md`, `doc/trace/I17.md`; what is wanted in the design; which failure cost most; what would make the next upgrade cheap.

## Appendix: what broke in the trial, by cause

| Cause | Where | Repair that worked |
| --- | --- | --- |
| Renamed lemmas (`if_pos`, `dif_neg`, `levelOne`, …), about 500 lines | everywhere | The new names; only warnings |
| `String.trim`, `dropRight`, `drop` changed or gone | `Audit`, `Bench`, `Lift.lean` | `trimAscii.copy`, `(dropEnd n).copy` |
| `given` is a keyword | `Lift.lean`, `G13Solve` | another name |
| `X.noConfusion h` takes other arguments, 48 uses | `RigidProofs`, `Checked`, `BranchSearch`, … | `nomatch h` |
| `simpa`, `split`, `rw`, `cases h : b` no longer see through a definition | `Fair`, `Equality`, `Unification`, `SortedModel`, `Branch`, `PairComplete`, … | name the definition, `show`, `by_cases` |
| Case split on a `Decidable` instance | `CapsuleCount` | `by_cases` |
| `getStructureLikeCtor?` gone; `exportEntriesFn` returns levels; `trustCompiler` gone; `ppDecl'` takes a phase | `CountGate`, `E8Rollback`, `AuditSelfTest`, `X4/IR` | per place; `AuditSelfTest` not repaired |
| “of class type is semireducible” (new warning) | `Transport`, `KeyShape`, `E8SpecProviders`, … | `@[instance_reducible]`, after checking that nothing relied on the other |
| Wording of Lean’s messages | about 35 pins | read, then pinned again |
| Generated evidence missing | `Combinations`, `P17Fault`, `Capability` | the two repairs above |
| At the end of the trial, not repaired | `PairRec` (a goal left), `Graph` (a `rw`), `PairFrame`, `Axioms`, `TypingSourceTests`, `CapabilityRecordTests`, `PairTypingTests` (pins), `PairSourceGen` (the audit, U2), `AuditSelfTest`, `ExactStore` | none |

What the readers see, as run:

```lean
import Lean
inductive T | z | s (t : T) | p (a b : T)
def T.sz (t : T) : Nat := match t with | .z => 0 | .s t => t.sz.succ | .p a b => a.sz + b.sz
open Lean in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let some c := (← getEnv).find? ``T.sz | return
  logInfo m!"{c.value!.getUsedConstants}"
-- 4.25.0: T, T.brecOn, Nat, T.below, T.sz.match_1, …, HAdd.hAdd, instAddNat (fifteen)
-- 4.36.0 and 4.37.1: T, T.brecOn, Nat, T.sz._f
```
