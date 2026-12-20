# Task brief: step V16 (a closure's description emitted with the lift; an allocation traced through instantiation)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-G3-NEG4-G4-V14-V15-P14-E8.md` (its section on V15, and step 3 of its order), `doc/reports/REPORT-V15.md` (F5, F8, P2, P3), and `doc/DESIGN.md` Q25, Q24

## Goal and scope

Step V15 made an instantiated summary a checked table. Two gaps remain, and both are about whether the data describes the program. Coverage by a summary can't see a missing allocation. And a closure's capture and body description are supplied beside the lift, not produced by it.

Parts, in stop order:

- **V16.1** The coarse composition lemma (V15's P2), stated as coarse.
- **V16.2** A witness that traces an allocation through instantiation.
- **V16.3** The description emitted with the lift, for the recognised shapes.
- **V16.4** The description connected to the lifted closure.
- **V16.5** The originating binding kept, for key proofs.

You may edit `Cleap/Bridge/Regions.lean`, `Cleap/Bridge/V10Tests.lean`, the lifter where it allocates sub-supplies and builds closures, and `Cleap/Meta/PairTarget.lean`. `doc/TASK-P15.md` edits the keys walk; V16.5 only records the identity, and doesn't change the walk.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0 at `7a7c743` (axioms: `propext`):

```lean
theorem covers_drop_child (s r : List Nat) :
    Covers [{ ident := [1], path := [0], kind := .delegate (.param "k") },
            { ident := [1, 0], path := [0, 0], kind := .alloc }] s r ↔
    Covers [{ ident := [1], path := [0], kind := .delegate (.param "k") }] s r
```

A delegation covers its whole region, so deleting the child allocation changes nothing that `Covers` can state.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| T1 | Two statements | *Coarse*: `Covers (instantiate env sum) s r` from `Covers` of the parts. Kept, for composition, and named as coarse in its doc comment. *Precise*: every allocation of a callee's summary has a traced image in the instantiated summary, with its rebased identity, path, kind and owner; a use folded onto its anchor's root is traced to that owner's root use. |
| T2 | Two kinds of path | A named callee's paths are rebased by the call. A closure's captured paths are already in the caller's coordinates. The trace says which. |
| T3 | Emission | For the shapes the generator recognises, the lifter emits the summary of each function and the capture and body description of each closure it builds, beside the lift. The walker `summaryOf` stays as a test oracle and is compared with the emission. |
| T4 | Connection | An emitted description is tied to the lifted closure by a checked equation or a conformance proof, per closure. A description that is well formed and belongs to another closure must fail this. |
| T5 | Four checks | Identity, table, composition and semantic conformance stay four checks with four names. None is derived from another. |
| T6 | Production refusals | `sharedRecSupply` and `recCallFault` stay until T4 catches both regressions below. Then they may be replaced; say whether they were. |
| T7 | Origins | The emitted identity of a use includes the binding it came from. It is recorded for the keys walk to read later; an identity used to find a proof never justifies merging two independent choices. |
| T8 | Owner numbers | Internal. A theorem or a test: reordering two independent entries gives an ownership relation equal up to renaming of owners. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| F1 | T1's coarse lemma | Required for V16.1 |
| F2 | T1's precise trace, for `instantiateV` | Required for V16.2 |
| F3 | T4, for the closures of V15's fixtures | Required for V16.4 |
| F4 | T8 | Wanted |

## Tests

| Id | Test |
| --- | --- |
| T1 | One child allocation deleted from an instantiated summary, the enclosing delegation left: the coarse statement still holds, the precise check fails. |
| T2 | Two individually valid captures exchanged between two closures: structural checks pass, T4 fails. |
| T3 | V15's partial-application mutant (`mutConst`): caught by T4, not only by the allowlist. |
| T4 | Emission against the walker on every body the walker's tests cover: equal, or each difference explained in the report. |
| T5 | A value read twice against two identical-looking producers at distinct sites: two origins (T7). |
| T6 | V13's and V15's tests, unchanged statements. |

## Acceptance criteria

1. No statement of V13 or V15 is weakened.
2. Every emitted declaration is recorded; registration and injected-failure tests for the emitting command.
3. Axioms unchanged.

## Out of scope

Two recursive calls in the model. Changing the keys walk. A bound on time from fuel.

## What to report back

`doc/reports/REPORT-V16.md`. Design findings matter most: what the lifter knows at allocation that the walker reconstructs; where emission and the walker differed; whether T4 is an equation or needed a weaker conformance. `doc/TRACE.md` section 125 is reserved.
