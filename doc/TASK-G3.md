# Task brief: step G3 (which binder is public, as data; several named inputs)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B8-V11-G2-NEG3-P13-S12-E7-V13.md` (its section on G2), `doc/reports/REPORT-G2.md` (F2, F3, F6), and `doc/DESIGN.md` D43, D41

## Goal and scope

Step G2 names the public binder with an argument (`#logic_graph q public x`). The generator resolves the name in the skeleton, emits `q.opened : OpenAt (source% q) q.body`, and later recovers the binder's index by counting constructors in that proof's body. The kernel checks that the opening is legal; the proposition doesn't say which binder was asked for. This step makes the selection data, extends it to several inputs of number type, and finishes two routes G2 left partial.

Parts, in stop order:

- **G3.1** The selection as data; the opening indexed by it.
- **G3.2** A named environment of several number inputs.
- **G3.3** Permutations: private and public.
- **G3.4** The unread input.
- **G3.5** Coverage without a solver premise for a program with no atom.

You may edit `Cleap/Bridge/Graph.lean`, `Cleap/Bridge/GraphGen.lean`, G1's and G2's test modules and `KicsLean/Graph.lean` (additions). `doc/TASK-G4.md` starts when this step and `doc/TASK-NEG4.md` have merged. `doc/TASK-NEG4.md` edits `KicsLean/Complement.lean` and `Cleap/Meta/NegClaim.lean`; `doc/TASK-V14.md` edits the pair source modules. Don't edit those.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| S1 | The selection | A typed value: the positions of the public binders among the leading unknowns, with their types. `OpenAt` takes it as an index, so the proposition records it. The body, the roots and the public environment are functions of it. |
| S2 | No recovery from proofs | Nothing reads a binder's index off the constructor spine of a proof term. A proof of `OpenAt sel …` through a helper theorem is as good as a direct one. |
| S3 | The report | The command prints, per public binder: source name, position, root. The check of the selection against the skeleton stays. |
| S4 | Whose responsibility | If a name isn't in the source syntax the reader sees, the record says which part of the name-to-position mapping is the elaborator's, in words, in the command's output. |
| S5 | Environment order | The public environment is ordered by a stated rule (source order of the binders), printed with S3. The user's statement (`numGraph`'s successor for several inputs) takes a named environment. |
| S6 | Private reordering | Keeps the graph, under the proved renaming (G2's B2, extended to several inputs and to a private unknown between two public ones). |
| S7 | Public reordering | Gives a proved permutation of the environment. Never a silent swap of coordinates. |
| S8 | The unread input | Its root is derived from allocation data (a typed root no unknown uses), not from a search bounded by 64 singleton paths; or it is a logical input with a proof that the graph is independent of it. Choose, record. The bound goes. |
| S9 | No atom | The open completeness proof is constructed apart from the schedule step that uses it. With `noAtom` proved for the same program, the solver premise is removed where the discovery theorem permits. |
| S10 | Closed-only | Stays for unsupported openings. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| A1 | `OpenAt` indexed by the selection; G2's theorems restated over it, with the old statements derived | Required for G3.1 |
| A2 | For two public number inputs: soundness and coverage over decoded values at a named environment, late-round and stopping guarantees kept | Required for G3.2 |
| A3 | S6 and S7 | Required for G3.3 |
| A4 | S8, for `constQ` and for a body that reads one of two public inputs | Required for G3.4 |
| A5 | S9: coverage for an atom-free query with no solver premise | Required for G3.5 |

## Tests

| Id | Test |
| --- | --- |
| T1 | Two inputs of one type with a relation that isn't symmetric (`x + 1 ≤ y`-shaped, or `y = x + x`), and a private unknown between them. |
| T2 | A mutant that changes only the chosen index and leaves the displayed name: refused. |
| T3 | A proof of the opening through a helper theorem: accepted, same selection (S2). |
| T4 | The two public binders swapped in source order: the permutation theorem; the two graphs differ on a concrete pair of inputs. |
| T5 | A5's query, and a negative control with an actual atom, where the solver premise stays. |
| T6 | G1's mutant and G2's tests, unchanged statements or derived. |

## Acceptance criteria

1. Axioms: at most `propext`, `Quot.sound`.
2. The registration fixture covers the commands as changed.
3. No statement in `KicsLean/NegProjection.lean` or `KicsLean/Complement.lean` changes.

## Out of scope

A public input of pair type (G4). A Boolean pairing. Negative requests.

## What to report back

`doc/reports/REPORT-G3.md`. Design findings matter most: what the surface gives for names and what it doesn't; whether the selection should also carry which unknowns are private witnesses; what a pair-typed public input will need from `OpenAt`. `doc/TRACE.md` section 113 is reserved.
