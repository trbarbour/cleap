# Task brief: step P8 (a constrained pair through the running search)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-P7-S8-V7-P6.md` (its first paragraph, P6, and item 3 of its order), `doc/reports/REPORT-P6.md` (F7, proposals 1 to 3), `doc/reports/REPORT-S8.md` (F1, F2), and `doc/DESIGN.md` D36, D41, D42, L14, L17, Q24, Q27

**Note of 18 December, after step E3 merged.** The product's instances no longer arrive through the test tree: a module that uses pairs imports the owner, `Cleap.Std.Prod`, itself (REPORT-E3 F7). Two more briefs now run beside this one, `doc/TASK-E4.md` (a module inventory and the audit; a module this step adds with generated claims must be in the audit's inventory) and `doc/TASK-NEG1.md`. When this step and S9 have both merged, E4's last part moves the runtime's numeral helper; don't move it here.

## Goal and scope

Three results agree on what a successful pair answer means, and none of them is about the running search. Step P7 relates source pairs to typed program meanings. Step S8 builds the right valuation at a checked leaf. Step P6 removed the assumption that kept a pair out of the search's interface. This step makes a pair program run: it returns `(x, x)` under `x ≥ 1` through the actual witness stream.

One law must be strengthened first. Read on `main` at `e82cb18`: `BranchTerm` (`KicsLean/Branch.lean`) asks `erase_good` and `realize_good` at the empty scope only. The product's goodness (`Cleap/Std/ProdInst.lean`) asks both fields to be good at the current scope, and a choice alternative extends the scope. So in the induction that erasure keeps a pair good, reaching `mk a b` below a choice gives `Good Γ a` for a non-empty `Γ`, where the field's law offers only `Good []`. A top-level pair of root holes doesn't show this.

Parts, in stop order:

- **P8.1** The field laws at every scope.
- **P8.2** The product's branch operations and their laws.
- **P8.3** The scope test.
- **P8.4** `(x, x)` under `x ≥ 1`, through the stream.
- **P8.5** Through an alias; against a contradiction.
- **P8.6** Source soundness and coverage for it, each on its own.

Five tasks run beside or after this one: `doc/TASK-S9.md` edits the search and the derivation (`BranchSearch.lean`, `Derive.lean`) and not the classes of `Branch.lean`; this step edits those classes and their scalar instances, and not the search. Whoever merges second re-bases. `doc/TASK-E3.md` moves nothing under `KicsLean/` or `Cleap/Std/`. `doc/TASK-P9.md` and `doc/TASK-V8.md` add modules. `doc/TASK-B7.md` starts after E3.

You may edit `KicsLean/Branch.lean` (the two laws and their instances), the generator's emitted instances if a law's statement changes (`Cleap/Meta/Connect.lean`, the emitted proof only), `Cleap/Std/`, and add modules and tests. Don't change `Certified`, `SourceSound`, `Covered`, `Simulates` or `TermTyping`. Don't weaken the product's goodness.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| M1 | The stronger laws | Erasure and realisation keep goodness at **every** scope, for a type that is to be a field. The present laws at the empty scope are the specialisations. The proofs for the lifted numbers and bits already have that form; check transport and the generated instances. If some client can prove only the closed law, the stronger one goes on a separate requirement for field types, and the report says who. |
| M2 | The product's operations | A branch probe for pairs that passes a guard's atom to the search; erasure, realisation and the joint meaning with atoms for a pair term; the laws of `BranchTerm` (`semA_realize`, `bprobe_cases`, `bprobe_realize`, `assume_extends`, the guard laws, `erase_good`, `realize_good`, `erase_typed`, and the two for a term without atoms). Written in the owner, generic in the field types, exported by the owner's public module (D42). |
| M3 | The bound | `LawfulAlts` for pairs from the bound of step P3, if it follows; otherwise stated as open with what is missing. Certification doesn't need it; coverage does. |
| M4 | Left then right | As the generated probe. A guard above the pair is probed before either field. |
| M5 | The acceptance statement | For the query's actual run: every candidate of every round is certified by `Certified.of_good_typed` at the product type, with no theorem special to pairs. And at each witnessed leaf, **one** valuation satisfies the decisions and the raw log, satisfies `ModelCert` at the raw columns, and gives the probe's own result a joint instance (`branch_witnessed_model`, `joint_of_leaf`). The value in that statement is the one the probe returned, not a typed term chosen afterwards. |
| M6 | Kept apart | The existence of one model at a leaf, source soundness, and coverage are three statements. A model with both fields equal to three shows nothing about every represented instance. |
| M7 | The view | The scalar view through the registered pair encoding (step P7). No encoding is written for the test. |
| M8 | Out of this step | A projection of an unopened pair inside a pair program: that needs `doc/TASK-S9.md`'s transition and is the joint test after both. Here the atoms are on number roots. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| G1 | The two laws at every scope for the lifted numbers and bits, and for the generated flat types by transport; the closed laws as corollaries | Required for P8.1 |
| G2 | `BranchProbe` and `BranchTerm` for `Prod.L α β` over field types that have them with G1's laws | Required for P8.2 |
| G3 | The scope test: a choice whose alternative builds a pair, one field a hole of the child the choice binds, the other below a guard that posts an atom. Erasure and realisation keep it good; it is certified; its answers are as its meaning says | Required for P8.3 |
| G4 | `constrainedPair`: under a guard `x ≥ 1`, the pair of the hole `x` twice. `Certified` for its program, from goodness and typing | Required for P8.4 |
| G5 | For `constrainedPair` at the default schedule: some round has a witnessed candidate; at every witnessed candidate, M5's one valuation, with both fields decoding to the same number and that number at least one | Required for P8.4 |
| G6 | The same with fields `x` and `y` and a unification of the two, with the atom on either; the same represented pairs | Required for P8.5 |
| G7 | With `x ≥ 1` and `x ≤ 0`: no candidate is witnessed at any round, and no coherent, well-typed valuation gives the program a value | Required for P8.5 |
| G8 | `SourceSound` for `constrainedPair` against a source term that observes the pairs `(n, n)` with `n ≥ 1`, proved from the meaning; and separately `Covered`, or the first obligation that blocks it, named | Required for P8.6 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| I1 | A top-level pair of two root holes, before G1 | Passes with the closed laws; kept to show it doesn't test the scope |
| I2 | G3 with the closed laws only | The induction fails at the field; pinned as a comment with the goal, or as a failing `example` under `#guard_msgs` |
| I3 | The witness's raw vector for G5 | One column for `x`; its value at least one; both fields read it |
| I4 | A solver model that gives `x` the value three | Both fields decode to three |
| I5 | Steps P3 to P7's pinned tests, and every scalar record | Unchanged, or each change listed |
| I6 | The owner check with the new instances | One owner; an instance of a runtime class for `Prod.L` declared outside the owner's modules is flagged, or the gap is reported |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] P8.1: G1, I1. P8.2: G2, I6. P8.3: G3, I2.
- [ ] P8.4: G4, G5, I3, I4. P8.5: G6, G7. P8.6: G8.
- [ ] No theorem special to pairs stands between the instances and `Certified`.
- [ ] `doc/TRACE.md` gains section 82. `doc/reports/REPORT-P8.md` is added.

## Out of scope

- A projection of an unopened pair (M8); sums (Q21).
- A generator for pair results, their legality walk and key shapes.
- `GoodAtEveryFuel` on the split interface and the remaining binding-search theorems (`doc/TASK-B7.md` and after).

## What to report back

In `doc/reports/REPORT-P8.md`: the status of each criterion and theorem; **design findings** against Q24, Q27, D36, D41, D42 and M1–M8, with evidence (this matters most). In particular: whether every field type could prove the laws at every scope; what the product's probe had to decide that the scalar ones don't; whether M5's valuation came from the search's own theorem or needed more; what blocked coverage, if anything; and what the generator would have to emit for a pair query. Don't edit `doc/DESIGN.md`; propose changes in the report.
