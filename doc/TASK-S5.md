# Task brief: step S5 (discovery evidence generated; Q26 for a recursive query)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V3-S4-P2.md` §1 and item 2 of its sequence, `doc/reports/REPORT-S4.md` (F1–F3, F6), `doc/reports/REPORT-V3.md` (F1, F4), and `doc/DESIGN.md` D41, D34, D38, L15, L19, L22, L24, Q20, Q26

## Goal and scope

Step S4 took `t6` from a source observation to a run. Two of its premises were discharged by evaluating a check on the generated term at fuel 0 (`t6_keysOK`, `t6_rootOK`), which works because `t6`'s meaning doesn't depend on fuel. A query that binds a recursion over an unknown has no such fuel: `call5` needs more fuel for larger observations (`bound_not_cmp`).

This step makes the route work for such a query, with its evidence generated at every fuel and instantiated at the fuel the pairing supplies. Nothing is to be read off a hand-selected fuel or an earlier successful run.

Parts, in stop order:

- **S5.0** Pin the two findings below.
- **S5.1** The reference premise generalised to legality at the posting branch.
- **S5.2** Pathwise key consistency, generated.
- **S5.3** `DemandBound` emitted per connection; the Boolean instance.
- **S5.4** Q26 for `call5`.
- **S5.5** A variant with a demanded numeric guard, beside a plain alternative.

Three tasks run beside this one:

- `doc/TASK-B3.md` edits `Cleap/Meta/Capability.lean`, `Cleap/Bridge/Statement.lean`, `Cleap/Bridge/T6Run.lean` and `Cleap/Meta/Typing.lean` (the statement constructor only);
- `doc/TASK-P3.md` edits `Cleap/Std/Prod.lean`, `Cleap/Meta/MonoTac.lean` and `Alts.lean`;
- `doc/TASK-K3.md` edits `KicsLean/RefSolver.lean` and `Cleap/Tests/EmptyLog.lean`.

You may edit `KicsLean/Derive.lean`, `AtomTheory.lean` (lemmas only), `Cleap/Meta/Connect.lean`, `Goodness.lean`, `Lift.lean`, `Typing.lean` (the walker's rules for a match site that calls an atom helper; not the statement constructor), add generator modules under `Cleap/Meta/`, add modules under `Cleap/Bridge/`, and add tests. Don't change the statements of `derive_aux`'s public corollary, `no_refusal`, `exactStore_of_valid`, `run_witnessed_any`, `CmpF.letF` or `t6_q26`; add the general forms beside them and keep `RootRefs` and `KeysOK` as sufficient lemmas.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## What was checked before this brief

Run on Lean 4.25.0 at `4cdb4e6`, with `import Cleap`, `Cleap.Tests.Basic`, `KicsLean.Derive` and `KicsLean.RefSolver`:

```lean
@[logic] def small (n : N) : N := atom!(n ≤ 2) &> n
@[logic] def predQ : N := let x : N := free; match x with | .zero => N.zero | .succ p => small p

#logic_typing predQ
-- predQ: not typed: it calls `M1.L`, which is not typed: cleap_typed: no congruence lemma closes the goal

#eval
  let r := searchP predQ.ctx (Linear.refSolver 4) 100 5 (predQ.L 6 Supply.root) 200
  (r.candidates.length, r.refused, r.exhaustive,
   r.candidates.map fun c => (c.answer.branch.log.cols, c.answer.branch.log.all fun e => e.2.rootOK predQ.ctx,
     match c.label with | .witnessed m => some m | .unresolved => none))
-- (2, [], true, [([], true, some []), ([ID.arg 0 (ID.prog [0])], false, some [0])])
```

So, for a generated query:

- **the search posts an atom on a field and is not refused.** The match decides `x` as a successor, the predecessor is `arg 0` of the root, and the post is legal at that branch. The run is exhaustive, with the constrained answer witnessed.
- **that post fails the root-only test**, so `RootRefs` is false for `predQ` and S4's derivation theorem doesn't apply to it. REPORT-S4 F1 says the lifter emits atoms only over root holes; this query shows otherwise.
- **the typing generator declines it**, at the match site that calls the helper.

A second fact, from REPORT-S4 F2 and Astra's review: `KeysOK` over all guards of a term is false for generated code once a choice is lifted out of an operand, because disjoint alternatives post different payloads under one key. It can't be the property generated at every fuel.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| A1 | `Good` and `Typed` | Unchanged. The evidence for discovery is generated beside them and bundled where a theorem needs it (D41). A query without it keeps its other capabilities. |
| A2 | References | The premise of `no_refusal` and of derivation becomes: every post reached on the path of `σ` passes `refsOK` at the branch where it is posted, under the derivation's invariant. `RootRefs` implies it and stays as a lemma. |
| A3 | Generating A2 | By the walk that proves goodness. A reference is legal when it is a number root, or a field whose parent the path has decided as a constructor with that field, at a number type. The match rule supplies that decision for the pattern's variables. Where the walk can't show it, the generator says which post and why, and issues no discovery evidence. |
| A4 | Aliases | Out of scope here: a field of an ID that is aliased, or a post before and after an alias merge. Don't normalise references in this step. If a case needs it, stop and report (see the note below the table). |
| A5 | Key consistency | Pathwise (`KeyCons σ t`), generated at every fuel. At a choice, each alternative is proved under its selecting decision. At sequential composition, keys that occur in both parts agree on the selected path. Fresh disjoint supplies suffice for independent allocations; a shared computation keeps its key, and its repeated posts are proved equal. A rule that checks each child alone would admit the clash example K9. |
| A6 | `KeysOK` | Kept as a sufficient check on small terms. Not required of generated code. One test fails the global check and passes the pathwise theorem. |
| A7 | Demand | `DemandBound.ofRef` emitted once per supported connection, as `LawfulBProbe` is. A Boolean reference instance. The measure is per fuel: it bounds decisions and posts of one successful evaluation and need not be uniform in fuel. Don't confuse it with the branching bound, which must hold across refinements (Q20). |
| A8 | Monotonicity | `recL_mono_arg` generated with `StepMono`, from a step monotone in predecessor and recursive result, and composed with monotonicity in fuel (D38). `LetCmp.of_mono` is the route to the comparison. |
| A9 | The fuel | The pairing (`CmpF`) gives a fuel `n` for the observation. Every generated premise is a theorem at every fuel and is instantiated at `n`. The threshold of the run may depend on the observation. |
| A10 | No shortcut | As S4's T9: the valuation and the path come from the source side. No fact from a concrete successful search, and no fuel chosen by inspection. |

A note on A4, for the report and not for this step. When aliases come, keep the original atom payload for comparing keys, and prove a separate translation to live store columns. Normalising only the admission test can admit a post that later breaks the raw log invariant; normalising only the stored payload can make a guard clash with itself on re-probe. A parent alias and an opened constructor are different facts: canonicalising the parent locates a decision and doesn't make one.

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| C1 | `no_refusal` and derivation from success with the reference premise of A2; `RootRefs` implies it | Required |
| C2 | Generated reference evidence for `predQ`, at every fuel; and typing for it, by the walker | Required for S5.1 |
| C3 | Pathwise key consistency generated at every fuel for `t6`, `e12`, `call5` and `predQ`; `t6_keysOK` and `e12_keysOK` no longer used by the run theorems | Required for S5.2 |
| C4 | A generated term for which `KeysOK` is false and the pathwise theorem holds (a choice lifted out of an atom's operand) | Required for S5.2 |
| C5 | `DemandBound` by transport, emitted; the two hand instances removed; a Boolean instance | Required for S5.3 |
| C6 | **Q26 for `call5`.** For every source observation `v` of `source% call5`: a stage from which every round of the reference schedule has a witnessed candidate whose branch holds under a valuation giving `v`; with stopping on, that or an earlier exhaustive snapshot that covers `v`. One theorem, quantified over `v`; no hypothesis left but the observation | Required for S5.4 |
| C7 | The same for a variant: `call5`'s recursion under a demanded guard on its unknown (say `atom!(b ≤ 3)`), offered beside a plain alternative with an empty log | Required for S5.5 |
| C8 | Q26 for `predQ`: each observation covered, the field post legal on the path | Required for S5.5 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| V1 | The run above, pinned | Two candidates, no refusal, a field column that fails `rootOK` |
| V2 | K9 (the clash) and K8 (a reused key, same payload) under the generated rule | K9 has no pathwise proof and the generator says so; K8 has one |
| V3 | A wrong-type post (an atom on a Boolean ID) | No reference evidence; the generator names the post |
| V4 | A field of a parent that the path has not decided | No reference evidence; S4's `deadField` control still refused at run time |
| V5 | `call5` at two observations of different size | The derivation's fuel differs between them; neither is chosen by hand |
| V6 | C7's query with the guard unsatisfiable | The plain answer is covered; the constrained alternative gives no candidate that holds |
| V7 | A mutant of `call5` that allocates in the duplicated argument (`call4M`'s shape) | Not paired, so not covered at the observation the original has |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned; new modules on the migration list.
- [ ] S5.0: V1, C4's term found. S5.1: C1, C2, V3, V4. S5.2: C3, C4, V2. S5.3: C5.
- [ ] S5.4: C6, V5, V7. S5.5: C7, C8, V6.
- [ ] No theorem of this step evaluates a check at a fixed fuel to discharge a premise of derivation.
- [ ] `doc/TRACE.md` gains section 57. `doc/reports/REPORT-S5.md` is added.

## Out of scope

- Aliased references and posts across an alias merge (A4); atoms on the fields of a pair.
- Registering coverage as a capability (`doc/TASK-B3.md`).
- Steps that allocate, and mutual recursion (Q25).
- Checked conditionals in the Q26 route.
- A bound on alternatives for rigid callees.

## What to report back

In `doc/reports/REPORT-S5.md`: the status of each criterion and theorem; **design findings** against D41, Q26, Q20 and A1–A10, with evidence (this matters most). In particular: the exact rule for key consistency at sequential composition, and whether shared computations needed more than "same key, same payload"; what the reference walk needs to follow an alias; whether the three generated properties should be one bundle or three; what `call5` needed that a general theorem for first-order recursion over numbers would also need; and whether typing of a match site that calls an atom helper exposed anything about the walker. Don't edit `doc/DESIGN.md`; propose changes in the report.
