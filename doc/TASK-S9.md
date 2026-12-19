# Task brief: step S9 (the transition at a post: opening a pair without losing the discovery proof)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-P7-S8-V7-P6.md` (S8, "A missing premise in the proposed switch", and item 2 of its order), `doc/reports/REPORT-S8.md` (F4, F5, F7, §3), and `doc/DESIGN.md` D36, D41, L17, L19, Q27

**Note of 18 December, after step E3 merged.** E3 moved nothing under `KicsLean/`. Two more briefs now run beside this one, `doc/TASK-E4.md` (a module inventory and the audit; it classifies any module this step adds) and `doc/TASK-NEG1.md` (one new module under `KicsLean/`, which imports none of the files this step edits). When this step and P8 have both merged, E4's last part moves the runtime's numeral helper out of `KicsLean/ReferenceMilestone.lean`; don't move it here.

## Goal and scope

Step S8 proved, beside the search, that a number projection of a live pair can be admitted by type, that opening one unopened pair keeps a branch valid and loses no valuation that holds (`open_one`, `KicsLean/PairField.lean`), and that a witnessed leaf has one valuation for decisions, log, certificate and value. It proposed the switch: admit by type at a post, and let the post's child carry the openings before the atom is logged.

Astra found that the switch as proposed breaks the proof that a derivation is discovered. Today a post leaves the map unchanged (`bchildren`, `KicsLean/BranchSearch.lean`), so the derivation's step reuses the old invariant on the map's roots. With openings, the map gains a key the invariant's fixed set of roots never contained.

## What was checked before this brief

On Lean 4.25.0 at `e82cb18`, with `p` a pair root that nothing else uses:

```lean
def t (g : ID) : N.L := .guard g (.atom (ge1 (.arg 0 p))) .zero      -- post `p.0 ≥ 1`, then zero
theorem roots_nil (g : ID) : N.L.roots (t g) = [] := rfl
theorem not_rootsIn (g : ID) : ¬ RootsIn (N.L.roots (t g)) [(p, .ctor 0 2)]     -- axioms: propext
```

`N.L.roots` skips an atom, so the term's roots are empty. After the opening the map is `[(p, ctor 0 2)]`, and `RootsIn`, the fourth field of the derivation's invariant `DInv`, is false for it. The size bound of `size_le` fails too: one map entry and one log entry against no positions and one possible post. So changing admission alone, with a proof that opening keeps valuations, leaves discovery unfinished. The present search still refuses the unopened projection; this is a gap in the proposal.

This step makes the switch for a **scalar result**, which separates admission, the finite bound and replay from the work of product probes (`doc/TASK-P8.md`).

Parts, in stop order:

- **S9.0** Pin the gap, and today's refusals.
- **S9.1** One operation that prepares a post.
- **S9.2** The enlarged universe, and the invariant under opening.
- **S9.3** The switch, in one change.
- **S9.4** The tests through the running search.

Five tasks run beside or after this one: `doc/TASK-E3.md` moves modules under `Cleap/` and none under `KicsLean/`; `doc/TASK-P8.md` edits `KicsLean/Branch.lean` (the field laws) and adds the product's branch operations under `Cleap/Std/`, and doesn't edit the search or the derivation; `doc/TASK-P9.md` and `doc/TASK-V8.md` add modules; `doc/TASK-B7.md` starts after E3.

You may edit `KicsLean/BranchSearch.lean`, `Derive.lean`, `Legal.lean`, `PairField.lean`, the modules that depend on them, and tests. **Don't change `Certified`, `ModelCert` or any statement of `Cleap/Bridge/Statement.lean`.** Don't edit `KicsLean/Branch.lean`'s classes.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** S9.3 is one change: don't merge a state in which admission and the derivation disagree.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| X1 | One operation | `preparePost` takes the map and an atom and returns the opened map, or a refusal with its reason. Admission, the child of a post and the refusal report all use its result; none recomputes it. |
| X2 | How it walks | Each reference's path from the top down, re-reading the current representative after earlier openings. It skips a constructor that is already justified, opens an undecided sole constructor, and rejects an inaccessible parent. Two paths may share an ancestor through an alias, so the second meeting of an ancestor finds it decided and passes; nothing requires it to be still undecided. |
| X3 | Its laws | The result is valid when the branch was (`open_one`, by induction along the walk). Every valuation that held still holds, and conversely. Every reference of the atom is reachable in the result. The result extends the map. Preparing twice is preparing once. |
| X4 | Deterministic | Openings add no branching: a pair has one constructor. Their cost is counted by the length of the walk, apart from the branching bound and from the node count; say where it is charged. |
| X5 | The universe | The fixed set of roots in `size_le` and `derive_aux` is extended with the roots of every reference in the finite list of possible posts on the chosen valuation's path (`DemandBound.posts`), representatives included (`canon_root`, `GrowsIn`). That list is fixed before the induction; `posts_mem` gives membership. |
| X6 | Two notions kept apart | The bound on possible map keys (X5) and a term's semantic read set. `N.L.roots` keeps its meaning for the second; don't make it include atom references to serve the first. |
| X7 | Progress | The fresh log entry gives the strict growth of a post's step even when no opening is needed, as today. |
| X8 | What stays | The alias-free and the opened-path cases are the special cases, by agreement lemmas (`refsOKT_of_refsOK`, `refsOK_of_refsOKT`). A field of an undecided number root is still a dead field: a number has two constructors. A pair as an operand still fails the type check. |
| X9 | Scope | Scalar results. The legality walk for generated code accepts a projection only if that is short once S9.3 is done; otherwise the term is built by hand and the report says what the walk needs. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| Z1 | `roots_nil` and `not_rootsIn`, and the failure of the present size bound for the opened branch | Required, pinned |
| Z2 | The laws of X3 | Required for S9.1 |
| Z3 | The invariant with the enlarged universe is preserved by every step, the post with openings included; the size bound with it | Required for S9.2 |
| Z4 | Soundness of the switched search, witnessed labels, `searchIStages_cert` and `Certified.of_good_typed`, with statements unchanged | Required for S9.3 |
| Z5 | The derivation from success and the run theorems (`run_witnessed_path` and its stopping form), with legality stated through `preparePost` | Required for S9.3 |
| Z6 | For the term above: a derivation at every coherent, well-typed valuation with `p.0 ≥ 1`; the run covers the observation zero, and its witness reads `p` as a pair whose first field is at least one | Required for S9.4 |
| Z7 | The same for a nested projection (`p.1.0` of a number beside a pair of numbers), and for a projection through an alias of two pair roots, in both orientations | Required for S9.4 |
| Z8 | Two projections `p.0` and `p.1` posted in one atom, and in two successive atoms: one opening, and the second post finds the parent decided | Required for S9.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| I1 | The term above, run through the present search before the switch | Refused as a dead field; pinned |
| I2 | The same after the switch | One answer; the map holds `p`'s constructor; the log holds the raw atom |
| I3 | `p.0 ≥ 1` and `p.0 ≤ 0` | The leaf is refuted; no answer; no refusal |
| I4 | A field of an undecided number root; a pair root as an operand | Refused, as a dead field and a wrong type |
| I5 | Every `#logic_record`, K7 and the benchmarks of REPORT-C3b | Unchanged, or each change listed |
| I6 | The cost of X4 on I2 and on Z7's nested case | Reported apart from nodes and from branching |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] S9.0: Z1, I1. S9.1: Z2. S9.2: Z3. S9.3: Z4, Z5, I5.
- [ ] S9.4: Z6 to Z8, I2 to I4, I6.
- [ ] No statement of `Cleap/Bridge/Statement.lean` changed.
- [ ] `doc/TRACE.md` gains section 81. `doc/reports/REPORT-S9.md` is added.

## Out of scope

- A pair program in the branch search (`doc/TASK-P8.md`); the joint test of the two is the step after.
- Sums, where a field's type needs the constructor (Q21). `LiveT.parent` stays as the rule that a dead parent has no live field.
- A relation on pairs.

## What to report back

In `doc/reports/REPORT-S9.md`: the status of each criterion and theorem; **design findings** against D36, D41, Q27 and X1–X9, with evidence (this matters most). In particular: what the enlarged universe had to contain, and whether representatives needed more than `canon_root`; whether any proof used that a post leaves the map unchanged beyond the invariant; where the walk's cost is charged; and what a pair program adds to this transition. Don't edit `doc/DESIGN.md`; propose changes in the report.
