# Task brief: step S3 (source slice with unknowns, and source claims bound to the source)

16 December 2026 · Drafted by Claude for Timothy Barbour · Amended later that day after `doc/REVIEW-55-61.md` (G2, C5, S3.4) · Follows `doc/REVIEW-39-53.md` §3 and §6, `doc/reports/REPORT-S1.md` §4, `doc/reports/REPORT-S2.md` §5, and `doc/DESIGN.md` L15, L17, D32, D34, Q12

## Goal and scope

Steps S1 and S2 gave the closed first-order core a meaning of its own and proved five generated queries equal to it. Two gaps remain before a "source proved" label means what it says, and before the open answers of step R1 have a source side:

1. **Registration.** `@[logic_capability q source]` fixes the program and reads the source term and the encoding off the registered theorem. So a true and useless theorem registers: for a query with both bit answers, take the source term `zero` and an encoding that sends both bits to `zero`.
2. **Unknowns.** The source layer has no free variables, no equality and no numbers, so `positive` has no source statement.

Parts, in stop order:

- **S3.0** Bind the source-level capability to the extracted term and a faithful encoding (D32).
- **S3.1** Extend the source layer: natural numbers, unknowns, strict equality and guards.
- **S3.2** Examples and controls in the source layer alone.
- **S3.3** Extend the reader, and prove the paired theorems for `positive`, `cyclic` and a cross-layer negative example.
- **S3.4** (Optional, a separate small PR) The argument-order regression for checked conditionals (D35). A callee takes `a` then `b`; the written condition mentions `b` before `a`; one of them fails and the other is free. Pin the answers and flags in `Cleap/Tests/Precondition.lean`, and state in the report which order governs: the callee's argument order or the condition's. This is the one file outside this brief's area you may edit.

Two tasks run in parallel:
- `doc/TASK-C3a.md` changes `Constraint.atom` in `KicsLean/Core.lean` and adds search modules;
- `doc/TASK-C2c.md` edits `KicsLean/Capsule*.lean` and adds a module under `Cleap/Meta/`.

(Steps E2 and C1b, which ran beside this brief when it was written, are merged.)

You may edit `Cleap/Source/`, `Cleap/Bridge/`, `Cleap/Meta/Capability.lean`, the capability tests, and add modules there. Don't edit `Cleap/Meta/Lift.lean` or anything under `KicsLean/`; if a runtime lemma is missing, prove it in the bridge and report it.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Inputs

- **Design:** `doc/DESIGN.md`: Meaning ("An answer denotes a relation"), Evidence ("Evidence keeps its meaning between layers"), D32, D34, Q12.
- **Review:** `doc/REVIEW-39-53.md` §3 ("Close the registration gap").
- **Code:** `Cleap/Source/` (`Ty`, `Tm`, `Derives`, `Obs`, `Controls`), `Cleap/Bridge/` (`Extract.lean` for `source%`, `Capability.lean` for `SourceLevel`, `Paired.lean`, `Mutants.lean`), `Cleap/Meta/Capability.lean` (`statementOf`), `Cleap/Tests/OpenAnswer.lean` (`positive`, `cyclic`, `answers_iff`, `cyclic_no_answer`).
- **Lean:** 4.25.0, core only.

## Rules

As in `doc/TASK-S1.md` and `doc/TASK-S2.md`. `CleapSource` imports only Lean core and itself, and `scripts/check-source-deps.sh` stays green. Proofs use at most `propext` and `Quot.sound`, pinned; no classical principle by name. No `sorry`, `partial`, `unsafe`, `native_decide`, or axioms.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| G1 | What `source` certifies | The statement is fixed, not unified: `SourceLevel (source% q) enc P`, where `source% q` is the term the reader extracts from `q`'s declaration, and `enc` is the encoding registered for the result type. A theorem with any other term or encoding does not register as `source`. |
| G2 | A faithful encoding | A class, one instance per connected result type, with the encoding and four laws: it is injective; every total source value of the type is the encoding of something; the encoding of every ordinary result is a total source value; and it preserves constructors, so that each constructor of the result type is sent to the source constructor of the same meaning. Instances for the bit type and for numbers. |
| G3 | Other pairings | A theorem about a hand-written term or another encoding registers under a separate kind, shown by `#logic_capabilities` as *paired with a supplied specification*, with the term and the encoding printed. An explicit route stays for a hand-proved equivalence: a theorem `Obs e v ↔ Obs (source% q) v` lets a pairing with `e` and the registered encoding count as `source`. |
| G4 | Existing registrations | `e1b`, `e2b`, `e3` use S1's trees, which `x1_*` prove equal to `source%`: re-register them as `source` through that equality. `e1p` and `e5` likewise, through their extraction equalities. None may silently lose the capability. |
| G5 | Numbers | A source type of natural numbers with `zero`, `succ` and a case construct. Values are partial: bottom, zero, or the successor of a partial value. |
| G6 | Unknowns | `free` is a term. `let x := free; e` derives with **any** approximation of the type for `x`, and every use of `x` sees approximations of that one value. An unknown is not a choice: it ranges over values, not over subterms. `Obs` stays the total observations: an unknown that the result doesn't mention is quantified away once. |
| G7 | Equality and guards | `a =:= b` derives success when both sides derive the same **total** value. `c &> e` derives `v` when `c` derives success and `e` derives `v`. Neither is defined on partial agreement. |
| G8 | What stays out | Functions, recursion, and a rule for dependent conditionals. `sumTo` therefore has no source statement yet. |

## Theorems

**Registration (S3.0).**

| Id | Statement | Requirement |
| --- | --- | --- |
| C1 | The fixed statement (G1) and the class (G2), with instances for bits and numbers | Required |
| C2 | Negative fixture: for a query with both bit answers, the theorem with the term `zero` and a constant encoding is true (prove it) and is refused as `source` | Required |
| C3 | Negative fixture: an unrelated source tree with the same observations is refused as `source` without an equivalence theorem, and accepted with one (G3) | Required |
| C4 | G4: the five existing queries keep `source` | Required |
| C5 | Negative fixture: the encoding that swaps the two bits is injective, onto and total (prove it), and is refused because it doesn't preserve constructors | Required |

**Source layer (S3.1, S3.2).** Each example in both directions.

| Id | Expression | Observations |
| --- | --- | --- |
| U1 | `let x := free; (x =:= zero) &> x` | exactly `zero` |
| U2 | `let x := free; (x, x)` at the bit type | the diagonal |
| U3 | `(free, free)` at the bit type | all four pairs |
| U4 | `let x := free; let y := free; (x =:= succ y) &> x` | exactly the successors |
| U5 | `let x := free; (x =:= succ x) &> x` | none |
| U6 | `let x := free; let y := free; (x =:= succ y) &> ((x =:= zero) &> x)` | none |
| U7 | `let x := free; zero` | exactly `zero`: an unused unknown neither fails nor multiplies |
| U8 | `let x := failed; let y := free; (y =:= zero) &> y` | exactly `zero` |

| Id | Statement | Requirement |
| --- | --- | --- |
| R1–R3 | Weakening, renaming and downward closure of S1 still hold with the new constructs | Required |
| N3 | A wrong semantics as a control: an unknown re-chosen at each use admits `(0, 1)` for U2 | Required |
| N4 | A wrong semantics as a control: equality on partial agreement (both sides derive a common approximation other than bottom) gives U5 an observation | Required |

**Bridge (S3.3).**

| Id | Statement | Requirement |
| --- | --- | --- |
| X1 | `source%` reads `free`, `=:=`, `&>`, and the constructors of the Peano type; `source% positive` is U4's tree and `source% cyclic` is U5's | Required |
| B1 | `SourceLevel (source% positive) enc positive.R.run`, from U4 and step R1's `answers_iff`; registered as `source` | Required |
| B2 | The same for `cyclic`, from U5 and `cyclic_no_answer`: both sides are empty | Required |
| B3 | U6 as a query: its generated program has no answers at any fuel, by binding alone, and the pairing holds. This is the source-side statement of `doc/TASK-C1b.md`'s regression, where the second equation is an arithmetic atom | Required |
| M4 | A mutant of `positive` whose result is a fresh unknown, not `x`: it answers `zero`, which the source excludes | Required |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes, including the source dependency check; axioms pinned.
- [ ] S3.0: C1–C5. `#logic_capabilities` output for the fixtures is pinned.
- [ ] S3.1 and S3.2: U1–U8, R1–R3, N3, N4.
- [ ] S3.3: X1, B1–B3, M4, or a report of exactly what is proved.
- [ ] `doc/TRACE.md` gains section 24. `doc/reports/REPORT-S3.md` is written.

## Out of scope

- Function clauses, recursion and `sumTo`; a closure test; pairs as query results.
- A count of derivations or a trace semantics (Q22).
- A verified reader.
- Constraint atoms in the source.

## What to report back

Write `doc/reports/REPORT-S3.md` with: the status of each criterion and theorem, with pinned axioms; **design findings** against D32, D34 and G1–G8, with evidence (this matters most), in particular whether total-value equality (G7) agrees with what `=:=` does on the target for open answers, and how `Obs` relates to L17's relation for a result that mentions an unknown; choices this brief didn't fix; and what the next slice needs: function clauses with structural recursion, then `sumTo` as a paired theorem with its fuel bound, then a rule for the checked conditional of `doc/TASK-E2.md`. Don't edit `doc/DESIGN.md`; put proposed changes in the report.
