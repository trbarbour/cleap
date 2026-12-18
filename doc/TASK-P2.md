# Task brief: step P2 (one owner for the product lift; conservation for a free pair root)

17 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B2-P1-U1.md` §2 and item 4 of its order, `doc/reports/REPORT-P1.md` (F3, F7, F8, F9), and `doc/DESIGN.md` D28, D39, L14, L16, Q21, Q24

## Goal and scope

Step P1 types a pair as a scrutinee or an argument, through a table elaborated right after `Prod` is lifted (`ensureProdTable`). Two things stand between that and wider use of products.

**Ownership.** `Prod.L` is made by `deriving Lifted` in each user module that needs it, and two such modules can't be imported together (REPORT-P1 F8). Moving the table beside the lift stopped a second table for one lift. It left two owners of the lift. This matters for separate compilation even when every example passes alone.

**Conservation.** A free pair root that returns a scalar (`firstFree`) is typed. Its context is not flat, so flat conservation isn't emitted, and the scoped theorem needs scope evidence the generator doesn't yet produce for it.

Products have three capabilities, and this step keeps them apart (Q24): a pair as a scrutinee or argument (done); a free pair root with a scalar result (this step); a pair-valued result (not this step).

Parts, in stop order:

- **P2.0** Pin the import clash.
- **P2.1** One canonical module for the product lift and its table.
- **P2.2** Conservation for a free pair root with a scalar result.
- **P2.3** Three diagnostics for a query without generated typing.

This step waits for parts A3 and A4 of `doc/TASK-S4.md` to merge: they edit `Cleap/Meta/Connect.lean`, `Typing.lean` and the lifter. `doc/TASK-V3.md` runs beside it and doesn't touch these files.

You may edit `Cleap/Meta/Connect.lean`, `Typing.lean`, `Types.lean`, add a library module for the product lift, edit `KicsLean/ScopedRepair.lean` (instances only), `Cleap/Bridge/PairTypingTests.lean`, and add tests. Don't change the statements of `answers_iff_raw`, the scoped conservation theorem, or `TermTyping.Typed`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| O1 | The owner | One importable module holds the standard product lift and its typing table. Clients import it and instantiate the evidence for their field types locally. |
| O2 | A second derivation | `deriving Lifted` for `Prod` in a module that can see the owner is refused or made a no-op, with a message that names the owner. Two independent derivations that meet at an import give a diagnostic that names both, not a bare clash of declarations. |
| O3 | The diamond | Two downstream modules import the owner and each uses pairs; a third imports both. Declarations are the same in all three, and evidence made in one is usable from the third. This is the acceptance test. |
| O4 | Scope for a free pair | Try `Completes.good_scoped` first, wherever goodness exists. Where it doesn't, a direct generated scope proof. Connecting `Prod` in full is not a condition. |
| O5 | The stricter scope rule | Kept: a field is in scope only under a decision on its own parent. Scope doesn't follow an alias to an opened ID. Weakening it needs a proof that opening evidence survives every alias merge, and is not attempted here. |
| O6 | `cleap.typing` | A generation switch. Off, it supplies no evidence: the query is untyped and loses the capability, unless a hand proof of the fixed statement is supplied, which is checked and audited. Diagnostics tell three cases apart: generation disabled, shape unsupported, proved by hand. |
| O7 | Sums | Out. When they come, execution computes a child's type code from the constructor the branch has established for the parent, and defers or narrows before one is known (D28). Nothing in this step may assume a field's type depends on its position alone in a way that blocks that. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| L1 | The owner's lift and table are definitionally what a user module derived before: the P1 typing results for `e1p` and `e5` hold with the import in place of the local derivation | Required for P2.1 |
| L2 | `firstFree.typed` and generated scope evidence; scoped conservation for it, so `answers ↔ answersRaw` | Required for P2.2 |
| L3 | A free pair with a constraint linking its two fields and a scalar result: typed, scoped and conserving | Required for P2.2 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| H1 | Two modules that each derive `Prod.L`, imported together | Fails today: pin how. After P2.1 with the owner: both import it and the third module builds |
| H2 | The diamond (O3), with a typing lemma proved in one leg and used in the join | Builds; one set of declarations |
| H3 | A module that derives `Prod.L` itself while importing the owner | The diagnostic of O2 |
| H4 | `#logic_typing firstFree` | Typed and conserving |
| H5 | A query with `cleap.typing` off and no hand proof; one with a hand proof; one of an unsupported shape | Three distinct messages; only the second has the capability, with the hand proof in its evidence |
| H6 | A nested pair outside the table, and a pair-valued result | Still refused, each with its own reason |
| H7 | The malformed-pair example and the consistent-alias example of step P1 | Unchanged |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] P2.0: H1 pinned as it fails. P2.1: L1, H1–H3. P2.2: L2, L3, H4, H7. P2.3: H5, H6.
- [ ] The registry keeps nine `source` results.
- [ ] `doc/TRACE.md` gains section 55. `doc/reports/REPORT-P2.md` is added.

## Out of scope

- A semantics and instances for pair-valued results.
- Sums and constructor-dependent field types (Q21).
- Other standard types (lists, options); the report may say what the owner pattern would need for them.
- Capsules.

## What to report back

In `doc/reports/REPORT-P2.md`: the status of each criterion and theorem; **design findings** against D28, D39, Q24 and O1–O7, with evidence (this matters most). In particular: whether the owner pattern generalises to other standard types, and to user types shared between modules; whether scope from goodness reached `firstFree` or a direct proof was needed; what a pair-valued result would need beyond instances; and whether any diagnostic still conflates disabled, unsupported and hand-proved. Don't edit `doc/DESIGN.md`; propose changes in the report.
