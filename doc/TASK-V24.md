# Task brief: step V24 (the exception for `List.filter`: the supply read by its type, uses matched once, the decision apart from its tests)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I12-V23-P22-G13-M7-A8.md` (section 1), `doc/NOTE-G3-LIFTER.md` section 6, and `doc/DESIGN.md` Q25

**Near the root:** V24.1 edits `Cleap/Meta/PairTarget.lean` (197 modules behind it). **A pull request of its own, after I14.1 and beside A9 and P23.** The rest is downstream.

## Goal and scope

Step V23 has a typed term for `List.filter`'s occurrences and one procedure that decides whether the obligation behind refusal G3 holds of a unit. Before production may rely on it, two readers have to be right: production's own check of the supplies, which looks at the wrong argument for a unit with a type parameter, and the comparison of returned functions, which can count one reading twice.

Parts, in stop order:

- **V24.1** The supply's place, read from the level's type.
- **V24.2** Recorded and read uses matched one to one, scope included.
- **V24.3** The decision and the writer in modules that import no tests.
- **V24.4** The exception, for this class and this refusal only.

You may edit `PairTarget.lean` (V24.1, V24.4), `V22CallRead.lean`, `V23*.lean`, `V20Filter.lean`, `V20G3Class.lean`, `V21*.lean`, `P22Tests.lean`, and new `Cleap/Bridge/V24*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

**The supply's place, run over the 19 lifted units with a fuel level that `V23Tests` sees.** `recCallSupplies` takes the third argument, which is right for a level over numbers with nothing in front. By type, `KicsLean.Supply` is the level's binder 4 (counted from 0) in nine units, `List.filter` among them, and in `V23Tests.sameSite`; 6 in `List.map` and `List.foldl`; 8 in `List.zipWith`; and no binder in the other seven, which are rigid (`List.append`, `Nat.add`). None has two.

**A trap in reading it.** `Supply` is an abbreviation of `Path`. A reader that reduces the binder's type finds no supply anywhere: the first version of this check did that, and answered "none" for all 19, which looks exactly like a rigid unit. Hence S2 below.

**No wrong answer comes from it today.** `List.filter` and `List.zipWith` are refused before this check, by the shape of their recursion.

**The comparison of uses.** `P22Tests.agreement` looks each record up with `uses.find? (·.path == u.path)`, so one reading may serve two records. `UseAt` has no scope, though `CallUse` has one. The appendix has a comparison with neither fault, its theorem, and the two counterexamples.

**What the exception will do for users: nothing yet, and that is a reason for V24.4 to be last.** Production's verdict on G3 is used in one place, and the shape test refuses every recursion over a list before it. So no program is accepted by granting the exception. What it gives is the mechanism, tested, for the day when the source language has lists (S8).

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| S1 | The place | The binder of the level's type that is written `Supply`, found through the telescope, implicit and instance binders counted. Used at a fully applied occurrence only. |
| S2 | None, or not understood | Four answers of one type: a place; no supply, where also no binder's type reduces to `Path`; several; not understood. The last two refuse. |
| S3 | Independence | The place comes from the level's type and never from the lifter's record. |
| S4 | Order | V24.1 with refusal G3 as it is. The test runs production's check directly on the unit, so an earlier refusal can't make it pass. |
| S5 | Uses | The key is scope, path and origin, and the two sides are equal as multisets (`agree`, appendix). `UseAt` gets a scope. Used by `P22Tests` and by W11 both. |
| S6 | Modules | `decideUnit`, the term, the writer and what they need import no fixture, no census and no test (`V20Filter` imports `Cleap.Tests.Basic` today). Commands that print stay apart from the procedure that decides. The check of I14's E3 gets one more line. |
| S7 | The exception | Production asks a registered checker, which is `decideUnit` where it is imported. No checker, a limit, a changed table, another unit's evidence, an arm that differs: the refusal stands, with its reason. It answers G3 and nothing else; every later check runs. |
| S8 | `Lift.lean` | **Not edited in this step.** Writing the arm from the term would give the same arm (compared for seven units) and rebuild everything above the lifter, for a class that no program can use yet. It is done when a rule for recursion over lists needs it. |
| S9 | A nested match | Stays refused. Turning a second selection into a known constant keeps the values and changes the operations that run; it needs its own proof first. |

## Theorems

| Id | Statement |
| --- | --- |
| H1 | `agree_iff`: the comparison holds exactly when each scope-qualified use is recorded as often as it is read. |

## Tests

| Id | Test |
| --- | --- |
| T1 | V24.1 on production's own check: a good polymorphic call; one more implicit parameter in front; a site that isn't a literal; `sameSite`, two independent calls at one site, **now refused**; one bound call read twice, accepted. |
| T2 | A mutant that reduces the binder's type, and one that takes the third argument: T1 fails for each. |
| T3 | V24.2: records (p, A), (p, A) against readings (p, A), (p, B); one relative path in two scopes with the origins exchanged. Both refused. |
| T4 | V24.3: the import check. |
| T5 | V24.4: evidence valid and another check failing: the other refusal is the outcome. Stale evidence, a changed table, an unreadable arm, no checker imported: refused. |

## Acceptance criteria

1. T1 to T4. Any pinned verdict that changes is listed with its reason; only units with two calls at one site may change.
2. The counts of `#calls_agree` are the same under the new comparison, or the difference is explained.
3. Axioms: `propext`, `Quot.sound`.

## Out of scope

`List.zipWith` (its continuations by constructor, its unused binders, its demand on a failing second list). Recursion over lists in the source language. The lifter.

## What to report back

`doc/reports/REPORT-V24.md`, `doc/trace/V24.md`: what a rule for recursion over a list would need from this class.

## Appendix: as run

`propext` and `Quot.sound` only. Core's `List.isPerm_iff` with `List.perm_iff_count` gives the same theorem with `Classical.choice`, so the comparison is written with counts.

```lean
/-! one-to-one, scope-qualified agreement of recorded and read uses -/
structure Use where
  scope : Nat
  path : List Nat
  origin : Nat
  deriving DecidableEq
def agree (recorded read : List Use) : Bool :=
  (recorded ++ read).all fun u => recorded.count u == read.count u
theorem agree_iff {xs ys : List Use} : agree xs ys = true ↔ ∀ u, xs.count u = ys.count u := by
  unfold agree
  rw [List.all_eq_true]
  constructor
  · intro h u
    by_cases hu : u ∈ xs ++ ys
    · exact eq_of_beq (h u hu)
    · rw [List.mem_append, not_or] at hu
      rw [List.count_eq_zero_of_not_mem hu.1, List.count_eq_zero_of_not_mem hu.2]
  · intro h u _; exact beq_iff_eq.mpr (h u)
#print axioms agree_iff
-- (p,A),(p,A) against (p,A),(p,B)
#guard !agree [⟨0,[1],0⟩,⟨0,[1],0⟩] [⟨0,[1],0⟩,⟨0,[1],1⟩]
-- one relative path in two scopes, the origins exchanged
#guard !agree [⟨0,[1],0⟩,⟨1,[1],1⟩] [⟨0,[1],1⟩,⟨1,[1],0⟩]
#guard agree [⟨0,[1],0⟩,⟨1,[1],1⟩] [⟨1,[1],1⟩,⟨0,[1],0⟩]

inductive Place where | at_ (i : Nat) | none_ | many (is : List Nat) deriving Repr
/-- the places of a level's binders whose type is a supply -/
def supplyPlace (G : Name) : MetaM Place := do
  forallTelescopeReducing (← getConstInfo G).type fun xs _ => do
    let mut is := #[]
    for x in xs, i in [0:xs.size] do
      if (← inferType x).isConstOf ``KicsLean.Supply then is := is.push i
    return match is.toList with | [] => .none_ | [i] => .at_ i | is => .many is
#eval supplyPlace ``Cleap.Bridge.V23Tests.sameSite.G
```
