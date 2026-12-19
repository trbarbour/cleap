# Task brief: step P10 (a demand bound for pairs; generated evidence for a pair result)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-NEG1-B7-P8-P9-V8-S9-E4.md` (its section on P8 and S9, and item 1 of its order), `doc/reports/REPORT-P8.md` (F5, F6, proposals 3 and 4), `doc/reports/REPORT-S9.md` (F8), and `doc/DESIGN.md` D36, D41, D42, L17, L19, Q24

## Goal and scope

Step P8 took a pair of one number twice under `x ≥ 1` through the witness stream to `cp_correct` (`Cleap/Bridge/PairRunP8Source.lean`). Two things in that route are by hand. The derivation is written out (`cp_derivation`), because pairs have no `DemandBound` instance and so `derivation_of_semA` doesn't apply. And goodness for a pair result is proved by hand, because the generator emits typing for a pair result and nothing else (`hPairRes_cert`, REPORT-P8 F6).

This step removes both, so that the next step can ask for a generated pair query with no proof written for it.

`DemandBound` (`KicsLean/Derive.lean`) has two jobs that Astra asks to keep apart. `roots` bounds which keys a map can gain: a conservative universe, where an overestimate costs only size. `posts` lists the atoms a path can post, and is used to prove key consistency: there an overestimate that unions the payloads of mutually exclusive paths can make a legal term look inconsistent.

Parts, in stop order:

- **P10.1** `DemandBound` for pairs, in the owner.
- **P10.2** The hand derivation replaced.
- **P10.3** Generated goodness, branching bound and order for a pair result.
- **P10.4** Generated key consistency.
- **P10.5** A second pair program, as a control on the bound.

Six tasks run beside or after this one: `doc/TASK-S10.md` restates `LegalProbe` and edits the legality walk (`KicsLean/Legal.lean`, `Cleap/Meta/Legal.lean`); **this step adds no instance of `LegalProbe` or `LegalShape` for pairs and doesn't edit those files** (legality for a pair program is supplied by hand here, as step S9 did for its terms, and is generated in `doc/TASK-P11.md`). `doc/TASK-V9.md` adds a generator module of its own. `doc/TASK-NEG2.md`, `doc/TASK-V10.md`, `doc/TASK-E5.md` don't touch these files. `doc/TASK-P11.md` starts when this step and S10 have merged.

You may edit `Cleap/Std/ProdBranch.lean` and add modules to the owner's stated set, edit `Cleap/Meta/Goodness.lean`, `Alts.lean`, `Keys.lean` and `Connect.lean` for a pair result, `Cleap/Bridge/PairRunP8Source.lean` (to replace the hand derivation; keep the old theorem as a regression), and add tests. Don't change `DemandBound`'s fields, `derivation_of_semA`, or any claim statement.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| J1 | `roots` | The union of the fields' roots and those of any guard above the pair. A conservative universe of possible map keys; an overestimate is allowed. |
| J2 | `posts` | Follows selection at the valuation, as the scalar instance does: the atoms the probe can post on the path the valuation takes, and no atom of an alternative it doesn't take. |
| J3 | Order | The probe's order (REPORT-P8 F3): a guard above the pair first; then the left field; the right field only when the left yields a value. The proof of `posts_mem` goes by the probe's cases in that order. A post of the right field while the left still demands a decision isn't on any path, and `posts` doesn't need it for membership; whether it lists it is decided by J2 and stated. |
| J4 | A rejected legal term | If key consistency fails for a term you believe legal, first check whether the failure comes from a post no path reaches. Report the term and the unreachable post. Don't weaken key consistency to pass it. |
| J5 | Where it lives | With the product owner (D42), generic in the field types, from the fields' instances. `Cleap.Std.ProdBranch` is in the owner's set; a new module must be added to that set and to the inventory. |
| J6 | What is generated | For a declaration whose result is a pair: `good` (the owner's `Good`, at `Simulates.Good []`, by the same walk as for scalars); `bbranching` through the owner's bound; the order `R`; `keyCons`. Each registered as generated evidence, with no hand line. |
| J7 | Legality | Not generated here. For the programs of this step it is proved by hand from the preparation not refusing (`preparePost_of_refsOK` for atoms on roots in scope). |
| J8 | Scope | Atoms on number roots, as in step P8. A projection of an unopened pair in a pair program is `doc/TASK-P11.md`. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| G1 | `DemandBound (Prod.L α β)` over field types that have it: `posts_mem`, `need_root`, `assume_spec` | Required for P10.1 |
| G2 | `cp_covered` and `cp_correct` re-proved with the derivation from `derivation_of_semA`; the hand derivation kept, and shown to be the one the theorem gives or its equal in conclusion | Required for P10.2 |
| G3 | For one `@[logic]` declaration with a pair result and a guard on a number root: `q.good`, `q.bbranching`, `q.R` and `q.keyCons`, generated; `Certified` from generated goodness and typing | Required for P10.3, P10.4 |
| G4 | A pair program with a choice above the pair whose two alternatives post different atoms under one guard key: `posts` at a valuation lists the selected alternative's atom only, and key consistency holds | Required for P10.5 |
| G5 | The same program with `posts` replaced by the union over both alternatives (as a definition beside, not an instance): key consistency fails, and the theorem names the two payloads | Required for P10.5, pinned |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| I1 | The record of G3's query | Certification with every dependency generated; no hand goodness |
| I2 | `hPairRes` of step P8 | Its hand goodness replaced by the generated one; the claim unchanged |
| I3 | A pair whose left field demands a decision and whose right field would post | The post is not reached before the decision; pinned through the probe |
| I4 | Step P8's pinned tests, and every scalar record | Unchanged, or each change listed |
| I5 | The owner check and the audit's inventory | The new instances are the owner's; the new generated names are audited |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned after merging `main`.
- [ ] P10.1: G1, I3. P10.2: G2. P10.3: G3 (goodness, bound, order), I1, I2.
- [ ] P10.4: G3 (key consistency). P10.5: G4, G5, I4, I5.
- [ ] No instance of `LegalProbe` for pairs; no claim statement changed.
- [ ] `doc/TRACE.md` gains section 90. `doc/reports/REPORT-P10.md` is added.

## Out of scope

- Legality for pair programs, and projections of an unopened pair (`doc/TASK-S10.md`, `doc/TASK-P11.md`).
- The source side of a pair query (`doc/TASK-V9.md`).
- Sums (Q21).

## What to report back

In `doc/reports/REPORT-P10.md`: the status of each criterion and theorem; **design findings** against Q24, D36, D41, D42 and J1–J8, with evidence (this matters most). In particular: whether `roots` and `posts` wanted to be two classes; what J3's order cost in the proof of `posts_mem`; whether any legal term was rejected and why; what the walk for goodness shares with the scalar one; and what `doc/TASK-P11.md` still has to generate. Don't edit `doc/DESIGN.md`; propose changes in the report.
