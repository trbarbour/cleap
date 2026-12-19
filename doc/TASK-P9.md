# Task brief: step P9 (the source rule for a pair with shared and private bindings, by hand)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-P7-S8-V7-P6.md` (P7, proposals 3 and 4, and item 4 of its order), `doc/reports/REPORT-P7.md` (F3, F4, proposals 3 to 5), and `doc/DESIGN.md` D34, D41, L15, L17, Q24

**Note of 18 December, after step E3 merged.** E3 has merged, so the modules this step imports are where they will stay: `Cleap/Bridge/PairSourceLemma.lean`, `PairComplete.lean`, and the encoding in `Cleap/Bridge/Encoding.lean`. `doc/TASK-E4.md` and `doc/TASK-NEG1.md` now run beside this one; E4 classifies the modules this step adds.

## Goal and scope

Step P7 proved `SourceLevel` for pair results by hand, with two convenient lemmas: independent fields under a hypothesis `Glue`, and one value used twice (`Cleap/Bridge/PairSourceLemma.lean`). The nested example `(x, (x, y))` fits neither and was proved directly. REPORT-P7 proposes a frame lemma that would give `Glue` from disjoint roots and monotonicity in fuel, and one lemma for a vector of let-bound unknowns.

Astra accepts both and corrects each.

## What was checked before this brief

On Lean 4.25.0 at `e82cb18`:

```lean
theorem glue_const (S) (A : Nat → α) (c : β)
    (h : ∀ n σ u, Instance σ (A n) u → u = c) : Glue S A A        -- no axioms
```

`Glue` holds between a field and **itself** whenever the field's value is determined, whatever it reads. So `Glue` is a property of the answer relation. It doesn't say that two fields share nothing, and no proof of it can be read as showing independence. Disjoint private roots are one sufficient way to prove it.

The second correction is about fuel, and was not run. A field's answer is existential in both fuel and valuation. A proof that composes two fields must keep **the same valuation** when it raises fuel. Raising fuel and then choosing a new valuation loses the link between the two fields.

This step is by hand, in new modules, before any generator for pair results.

Parts, in stop order:

- **P9.1** The frame lemma, with read sets.
- **P9.2** `Glue` from disjoint private roots.
- **P9.3** The environment rule: shared and private parts.
- **P9.4** Rules at the outside of a pair.
- **P9.5** The discriminators.

Five tasks run beside or after this one: `doc/TASK-E3.md` may move the modules this step imports; add new modules only, and whoever merges second fixes imports. `doc/TASK-P8.md`, `doc/TASK-S9.md`, `doc/TASK-V8.md` (which builds an agreement vocabulary for recursion: use the same names for the same notions, and say in the report where the two meet), `doc/TASK-B7.md`.

You may add modules under `Cleap/Bridge/` and tests. Don't change `SourceLevel`, `Glue`, `SourceLevel.pair_of_joint`, `pair_indep` or `pair_share`; they stay, as specialisations.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| J1 | Raising fuel | Take the two witnesses at fuels `i` and `j`. Raise both to the larger by preservation of a successful value **at each original valuation**. Only then merge. |
| J2 | Read sets | At the common fuel, a finite set of roots per field, with a locality theorem: the field's meaning is the same under two coherent, well-typed valuations that agree on the set. Choices, bindings and the operands of guards all count. The roots a field allocates are not the whole set: a field also reads what it imports. The agreement lemmas for numbers (`Cleap/Bridge/PairComplete.lean`) are the model. |
| J3 | Merging | By **root assignments**, with decidable membership: the left valuation's roots on the left read set, the right's elsewhere. Descendants are rebuilt coherently from the roots, and well-typedness is proved in the common context. Choosing pointwise between arbitrary field IDs can disconnect a child from its parent; don't. |
| J4 | Overlap | Where read sets overlap, the two valuations must agree on the intersection. Work at the granularity of roots first: two projections of one root are a reason to use the joint rule, even if their final IDs differ. |
| J5 | The environment rule | Fix one realisation of each shared binding. Derive both fields relative to that environment, each extending only its private choices. Prove that the two extensions agree on the shared part, then merge. Hide the shared bindings existentially only **after** pairing. |
| J6 | Partial derivations | The rule keeps the source's partial derivations for a shared `let`. It doesn't ask every shared expression to have a total value before either field runs: a successful pair of constants whose unused binding fails must still pair. |
| J7 | The outside | `SourceLevel.pair_of_joint` assumes the target is `mk (A n) (B n)` at every fuel. A choice between two whole pairs, a guarded pair, and a pair that is cut at small fuel each need a rule above the pair. |
| J8 | The old lemmas | `pair_share` and `pair_indep` are re-derived from J5's rule, and stay as the convenient forms. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| G1 | `glue_const`, pinned, with one instance in which the two fields read one shared bit and return constants | Required, pinned |
| G2 | Locality for the lifted bits and numbers, over a read set (J2); merging of two coherent, well-typed valuations by roots (J3) | Required for P9.1 |
| G3 | `Glue` for two fields with disjoint read sets, each monotone in fuel, through J1 | Required for P9.2 |
| G4 | The environment rule of J5, for a vector of shared bindings and two fields with private choices | Required for P9.3 |
| G5 | `pair_indep` (given G3) and `pair_share` from G4; `nestQ_source` re-proved from G4 with no joint relation proved by hand | Required for P9.3 |
| G6 | A rule for a choice between two pairs, and one for a guarded pair; a pair cut at fuel 0 and present from fuel 1 | Required for P9.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| C1 | `(x, (x, y))` with `x` shared and `y` independent | Exactly four observations. Independent ranges for the three positions would give eight, and conflating `x` with `y` two; both are excluded by name |
| C2 | The same with a private choice inside one field only | The count multiplies for that field alone |
| C3 | A pair of two constants under a `let` whose bound term fails and is unused | Pairs; the rule doesn't demand the binding |
| C4 | A choice between `(0, 0)` and `(1, 1)` | Two observations. A target that distributes the choice into the fields, giving four, fails `SourceLevel`, with `(0, 1)` named |
| C5 | Two fields that are projections of one pair root | Refused by G3's hypothesis; paired by G4 |
| C6 | Axioms of G2 to G6 | Pinned |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] P9.1: G1, G2. P9.2: G3, C5. P9.3: G4, G5, C1 to C3.
- [ ] P9.4: G6, C4. P9.5: C6, and the discriminators as theorems.
- [ ] No statement of step P7 changed.
- [ ] `doc/TRACE.md` gains section 83. `doc/reports/REPORT-P9.md` is added.

## Out of scope

- A generator for pair results. The report says which of G2 to G6's hypotheses a generator has in hand.
- Atoms in a pair result (`doc/TASK-P8.md`), and the raw route (conservation for a pair).
- Recursion inside a field beyond what monotonicity in fuel covers; allocation in recursive steps (`doc/TASK-V8.md`).

## What to report back

In `doc/reports/REPORT-P9.md`: the status of each criterion and theorem; **design findings** against D34, D41, Q24 and J1–J8, with evidence (this matters most). In particular: whether J1 was needed as stated, with an example where choosing a new valuation after raising fuel goes wrong; what a read set had to include; whether root granularity was enough; how G4's environment relates to the pairing's environments (`Snd`, `CmpF`); and what a generator would emit. Don't edit `doc/DESIGN.md`; propose changes in the report.
