# Task brief: step S10 (legality per reference, stated through the preparation of a post)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-NEG1-B7-P8-P9-V8-S9-E4.md` (its section on P8 and S9: "Refine proposal 4", and proposal 5), `doc/reports/REPORT-S9.md` (F3, F4, F7, proposals 4 and 5), and `doc/DESIGN.md` D36, D41, L17, L19, Q27

## Goal and scope

Since step S9 the search admits a post by `preparePost` (`KicsLean/Prepare.lean`), which opens each undecided sole-constructor parent on a reference's path. Legality for generated code hasn't followed. Read on `main` at `98c5ab6`: `LegalProbe.probe` (`KicsLean/Legal.lean`) still concludes `a.refsOK S b.map = true`, and the atom rule of the legality walk asks `AtomRefs`, every reference in the scope. A projection of an unopened pair is in no scope, so no generated term may post on one; step S9's terms were built by hand.

REPORT-S9 F7 proposes a second atom rule: every reference through sole constructors, with a number type. Astra points out that two rules for a whole atom miss an atom that mixes the two kinds.

## What was checked before this brief

On Lean 4.25.0 at `98c5ab6`, with a number root `n` decided as a successor, a pair root `p` undecided, and the atom `n.0 − p.0 ≤ 0`:

| Check | Result |
| --- | --- |
| Both references have a number type | yes |
| Rule "all in scope" (`refsOK`) | **refused** |
| Rule "all through sole constructors" (`solePathB` on every reference) | **refused**: `n.0`'s parent has two constructors |
| `solePathB` per reference | `n.0`: no. `p.0`: yes |
| `preparePost`, references in either order | **admitted**; the map grows by one entry |
| The same atom with `n` undecided | refused |

So the search admits the atom, and neither whole-atom rule would let a generated term post it.

Parts, in stop order:

- **S10.1** The rule per reference.
- **S10.2** `LegalProbe` through non-refusal.
- **S10.3** The generated walk.
- **S10.4** Measurements beside the node count.

Six tasks run beside or after this one: `doc/TASK-P10.md` edits the product owner and the generator's goodness, bound and key modules, and adds **no** instance of `LegalProbe` for pairs; this step owns `KicsLean/Legal.lean`, `Cleap/Meta/Legal.lean` and the generated `unify_lg` lemmas. `doc/TASK-V9.md`, `doc/TASK-NEG2.md`, `doc/TASK-V10.md`, `doc/TASK-E5.md` don't touch these. `doc/TASK-P11.md` starts when this step and P10 have merged.

You may edit `KicsLean/Legal.lean`, `Prepare.lean` (lemmas and the measurements), `Derive.lean` (the legality premise only), `Cleap/Meta/Legal.lean`, the emitted legality lemmas in `Cleap/Meta/Connect.lean`, and tests. Don't change `preparePost`, the search, or any statement of `Cleap/Bridge/Statement.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** S10.2 is one change: the class, its instances and the emitted lemmas move together.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| X1 | The rule | An atom is legal at a scope when **each** reference has a number type and is justified in one of two ways: by the scope, as today, or by a path of sole constructors (`SolePath`). Different references of one atom may use different ways. |
| X2 | Its proof | By folding over the references in the order the walk takes them. Each step either leaves the map unchanged (a reference in scope stays reachable under any valid extension) or opens ancestors (`prepareID_ok_of_solePath`). The invariant carried through the fold is that references already handled stay reachable under each valid extension of the map. |
| X3 | The class | `LegalProbe.probe` concludes that the preparation doesn't refuse, and that every reference of the atom is reachable in its result. The present conclusion is derived where every reference is in scope (`preparePost_of_refsOK`), by agreement. |
| X4 | Dead and ill-typed stay different | A reference that no constructor justifies and no opening can supply is a dead field. A reference that is reachable and not a number is a wrong type. The rule refuses both; the diagnostics of the walk say which. |
| X5 | Decidable | `SolePath` and the type check are decided, so the generated walk discharges X1 by evaluation, as it does `AtomRefs` today. |
| X6 | Existing instances | The lifted numbers and bits, and generated types by transport, get the restated law from their present proofs through X3's agreement. No generated query loses legality. |
| X7 | Measurements | Path visits and actual openings are counted apart (`prepareCost`, the growth of the map). Several references may each traverse an ancestor that is opened once. Neither count is the cost of looking up representatives, and no statement says so. They are reported beside the node count; no credit policy changes. |
| X8 | One evaluation | The child of a post, the refusal and its reason agree because they apply one pure definition. Where the search consumes more than one of them at a node, it shares one prepared result. Show it by the code's shape or a test; it is not a theorem about cost. |
| X9 | Scope | Scalar results. A `LegalProbe` instance for pairs is `doc/TASK-P11.md`'s, on this class. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| Z1 | The table above, pinned: the mixed atom is refused by both whole-atom rules and admitted by the walk in either order | Required, pinned |
| Z2 | X1 implies that the preparation doesn't refuse, at every valid branch whose map decides the scope; with every reference reachable in the result | Required for S10.1 |
| Z3 | The restated `LegalProbe`, with instances for the lifted numbers and bits; the present statement as a corollary under `AtomRefs` | Required for S10.2 |
| Z4 | The derivation from success and the run theorems with the restated legality premise; every use on `main` re-proved | Required for S10.2 |
| Z5 | For a generated `@[logic]` term that posts the mixed atom below a match on `n`: legality generated, a derivation, and coverage of its observations | Required for S10.3 |
| Z6 | Step S9's hand-built terms (`z6`, the nested and the aliased projections): legality now from the walk, by evaluation | Required for S10.3 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| I1 | Both orders of the mixed atom's references; the same reference twice in one atom | Legal; one opening |
| I2 | A projection through an alias of two pair roots, in both orientations | Legal |
| I3 | A field of an undecided number root in a generated term | Refused by the walk as a dead field, naming the reference |
| I4 | A pair root as an operand | Refused as a wrong type, naming the reference |
| I5 | Every generated `legal` evidence in the tree | Unchanged in statement up to X3; none lost |
| I6 | Visits and openings for `p.0 + p.1`, and for two atoms on `p.0` in succession | Visits counted per reference; one opening in each case |
| I7 | If the surface doesn't yet read a projection in an atom | Pinned, with the term for Z5 built through the lift by hand and the refusal reported |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned after merging `main`.
- [ ] S10.1: Z1, Z2. S10.2: Z3, Z4, I5. S10.3: Z5, Z6, I1 to I4, I7.
- [ ] S10.4: I6, and X8 shown.
- [ ] No statement of `Cleap/Bridge/Statement.lean` changed; `preparePost` unchanged.
- [ ] `doc/TRACE.md` gains section 91. `doc/reports/REPORT-S10.md` is added.

## Out of scope

- Pair programs (`doc/TASK-P10.md`, `doc/TASK-P11.md`).
- A credit policy that charges the walk, and any renewed progress proof for one.
- Sums: `LiveT.parent` stays the rule that a dead parent has no live field (Q21).

## What to report back

In `doc/reports/REPORT-S10.md`: the status of each criterion and theorem; **design findings** against D36, D41, Q27 and X1–X9, with evidence (this matters most). In particular: what the fold's invariant had to be; whether any instance couldn't prove the restated law; what the surface reads today of a projection in an atom; the measurements; and what a `LegalProbe` instance for pairs will need. Don't edit `doc/DESIGN.md`; propose changes in the report.
