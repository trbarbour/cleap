# Task brief: step A7 (matches on a predecessor: one that ignores it, and three alternatives)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I10-V21-A6-G11-M5-P20-E14.md` (section 3, A6), and `doc/DESIGN.md` Q26

**Near the root:** `Cleap/Meta/PairTarget.lean` (about 125 modules downstream) and `source%`. `doc/TASK-V22.md` edits the validator's part of `PairTarget.lean`: land one, then refresh the other.

## Goal and scope

After A6 the first refusal a user meets with nested cases is the table of matchers. It hides two different problems, of which one is small.

Parts, in stop order:

- **A7.1** A row for a successor branch that ignores its predecessor.
- **A7.2** `source%` for a match with three alternatives.
- **A7.3** A row for the matcher of three alternatives.
- **A7.4** Refinement and messages over both.

You may edit the table and the prediction in `PairTarget.lean`, the translation behind `source%`, `Cleap/Source/CaseRefine.lean`, the pairing rules of the bridge, and new `Cleap/Bridge/A7*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run in Lean 4.25.0 on `main` at `0ed84b2`:

- `match y with | 0 => x | succ _ => succ x`: `source%` reads it. The lifter makes `M1.L : Nat → (Unit → N.L) → (Unit → N.L) → N.L → N.L`, whose successor arm runs the continuation without touching the predecessor. **The program is right; only the table has no row for it.** The same with `y := succ failed`.
- `match y with | 0 => … | succ 0 => … | succ (succ w) => …`: refused before the table, by `source%`: "a `match` on a number needs two alternatives". The matcher has three continuations.
- **Demand tells source terms apart that agree on every total number** (proved, no axioms; the code is below). On `succ failed`, a case that ignores its predecessor derives its branch's value, and a case that inspects the predecessor and gives that same value in both branches derives only the undefined value.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Z1 | The ignoring branch | One row: the successor continuation takes `Unit`. The source term is the case whose successor branch doesn't read the bound variable. The pairing rule has no premise about the predecessor. |
| Z2 | The source of three alternatives | A nested case: on the number, and in the successor branch on the predecessor. The predecessor is inspected only where the compiled match inspects it. Where Lean merges alternatives so that a value is given without inspecting the predecessor, the source term doesn't inspect it either; if the reader can't tell, it refuses. |
| Z3 | The row | Evidence that each continuation is given the right field, that one is selected for each total number, and that nothing beyond the predecessor is demanded. The forms of V21's list matcher evidence may be reused; the meaning of the source term depends on no validator. |
| Z4 | Partial predecessors | A test of every row: `succ failed` with a branch that ignores the predecessor (a result) and one that needs it (none). |
| Z5 | Refinement | `refineAll` over nested cases as it is; a repeated match on the outer variable inside the third alternative is a test. |
| Z6 | Messages | A mismatch names the alternative by its pattern. If P21 has landed, by its record; otherwise by its number. |
| Z7 | More alternatives | The rule for three is stated so that four follow by iteration. Only three are served. |

## Theorems

| # | Statement |
| --- | --- |
| H1 | The pairing rule for Z1, with soundness and coverage by the public assembler. |
| H2 | The nested case has the compiled match's results at every number, partial ones included. |
| H3 | The pairing rule for Z3. |

## Tests

| Id | Test |
| --- | --- |
| T1 | Z4's four programs, by theorem and by a run. |
| T2 | A mutant source term for the first shape that inspects the predecessor: every total number agrees, and the partial one tells them apart. |
| T3 | A mutant matcher that gives the third continuation the outer predecessor: refused. |
| T4 | Shadowing; a repeated match on the outer variable; the scrutinee returned from each of the three branches. |
| T5 | Every program paired before: target and pins unchanged. |

## Acceptance criteria

1. Every refusal that remains names its shape.
2. Axioms: `propext`, `Quot.sound`. No `sorry`; `partial def` in metaprogram code only.

## Out of scope

A readable graph for a case on a number, unless it falls out. Pairs. Lists.

## What to report back

`doc/reports/REPORT-A7.md`, and the entry `doc/trace/A7.md`: whether Lean ever merged alternatives in a way Z2 had to refuse; the next refusal a user meets.

## Appendix: the demand test

Compiled against `main` at `0ed84b2`; no axioms.

```lean
/-- ignoring the predecessor of `succ failed` -/
def tIgn : Tm [] .nat := .caseNat (.succ .failed) .nzero (.succ .nzero)
def tInsp : Tm [] .nat := .caseNat (.succ .failed) .nzero (.caseNat (.var .here) (.succ .nzero) (.succ .nzero))
theorem sf {w : Val .nat} (hw : Derives .nil (.succ .failed : Tm [] .nat) (.succ w)) : w = .bot := by
  rcases Derives.succ_iff.mp hw with h | ⟨x, h, hx⟩
  · cases h
  · cases h; cases hx; rfl
theorem insp_none (v : Val .nat) (h : Derives .nil tInsp v) : v = .bot := by
  rcases Derives.caseNat_iff.mp h with h | ⟨h1, -⟩ | ⟨u, h1, h2⟩
  · exact h
  · rcases Derives.succ_iff.mp h1 with h | ⟨x, h, _⟩ <;> cases h
  · cases sf h1
    rcases Derives.caseNat_iff.mp h2 with h | ⟨h3, -⟩ | ⟨u, h3, -⟩
    · exact h
    · cases Derives.var_iff.mp h3
    · cases Derives.var_iff.mp h3
theorem ign_has : Derives .nil tIgn (.succ .nzero) :=
  Derives.caseNat_iff.mpr (.inr (.inr ⟨.bot, .succ .bot, .succ .nzero⟩))
```
