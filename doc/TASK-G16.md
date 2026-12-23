# Task brief: step G16 (several guards before a pair)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-G15.md` (sections 3 and 6) and `doc/DESIGN.md` D34, D41

**Near the root:** `Cleap/Meta/PairEnvEmit.lean` and `Cleap/Bridge/PairEnvKit.lean`; lands alone among the changes that rebuild much.

## Goal and scope

`atom!(p.1 = p.2) &> atom!(1 ≤ p.1) &> p` is a program anyone would write, and its graph is refused because the reader takes one guard. It is the most frequent refusal of ordinary programs since step G15.

Parts, in stop order:

- **G16.1** A list of atom guards before the result.
- **G16.2** A second name of the pair, resolved before an atom or the result is read: one pair by two names in one atom, and a `match` after the guards.
- **G16.3** A constant beside a pair's field in one atom.

You may edit `PairEnvEmit.lean`, `PairEnvKit.lean`, `GraphGenPair.lean`, `G15*.lean`, the tests that pin their refusals, and new `Cleap/Bridge/G16*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read on `main` at `f07fa1de`; nothing was run.

- The refusal is one line, `PairEnvEmit.lean:883`, but what is behind it is not. `JGuard` holds one guard, one `guard_shape` is emitted for each query, and `SourceLevelA.env_rule2` takes one guard's reader.
- `P11Surface.gEq` has two atoms and `gEq8` three. `P11Alias.m6`, `m7` and `m8` also unify two unknowns with `=:=`, which isn't an atom. They stay refused, by that name.
- `G15Atom.lean` reads operands for atoms over numbers; the reader for a pair's fields is a separate one in `GraphGenPair.lean`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| E1 | How a list is read | By a rule that takes the guards one at a time and leaves a result of the same form, so that one guard is the list of one. If the rule can't be made to compose, a rule for a list of atoms, proved by induction on it, is the second choice. A rule for exactly two is not |
| E2 | Meaning | The graph is the conjunction of the atoms in their order. A guard is a condition on the valuation, so the order can't change the set of results; it can change when a failure is seen. State both |
| E3 | Identity | Each guard has its own identity in the program, and each posted atom its own constraint. Two equal atoms are two guards and one condition. The key equations are stated for each |
| E4 | One pair opened by several guards | The pair is opened once, by the first guard that reads it. The later ones find it open (step S9). The shape equation says which |
| E5 | A guard over constants only | Evaluated where it stands, as in step G15; a false one gives a graph with no results whatever follows it |
| E6 | A second name | Resolved to the pair's root before operands are read. A `match` after the guards opens a pair that is open already, or opens it there if no guard read it: both are tested |
| E7 | `=:=` between guards | Refused as such, in words that name it. Atoms alone are this step |

## Tests

| Id | Test |
| --- | --- |
| T1 | `gEq`: the graph `∃ p₁ p₂, p₁ = p₂ ∧ 1 ≤ p₁ ∧ v = (p₁, p₂)`, with claims, soundness and coverage. `gEq8`: a graph with three conditions, and a proof that it has no results |
| T2 | Mutants of the emitter: the second guard dropped, the two exchanged with their identities kept, the second given the first's identity. The first and the third are refused; the report says what the second is |
| T3 | Two equal atoms; two atoms on different pairs; an atom over constants first, and last |
| T4 | `let q := p; atom!(p.1 ≤ q.2) &> p`; a `match` after one guard and after two, on the pair that they read and on another |
| T5 | `atom!(p.1 ≤ 2) &> p` and `atom!(1 ≤ p.2) &> p` in one program |
| T6 | A public number in the second guard only |
| T7 | `m6`, `m7`, `m8`: refused, naming `=:=` |

## Acceptance criteria

1. No program that has a graph loses it, and no graph changes.
2. The table of step G12 and the scan of step G14 are made again; the refusals “a second guard” that remain are listed with the construct that causes each.

## Out of scope

An atom over two pairs (G15's P3), a real choice before a pair, a guard inside a field, `=:=` as a guard.

## What to report back

`doc/reports/REPORT-G16.md`, `doc/trace/G16.md`: which rule of E1 was used, the scan, and the time of the slowest generated graph before and after.
