# Task brief: step V8 (support indexed by fuel and stable identity, starting from a reordered proof)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-P7-S8-V7-P6.md` (V7, P2 and P3, and item 4 of its order), `doc/reports/REPORT-V7.md` (F3, F4, F6, P2, P3), and `doc/DESIGN.md` D34, D38, L8, L15, Q25

**Note of 18 December, after step E3 merged.** E3 has merged, so the modules this step imports are where they will stay: `Cleap/Bridge/CaseRec.lean`, and the recursion rules now in `Cleap/Bridge/PairRecRules.lean`. `doc/TASK-E4.md` and `doc/TASK-NEG1.md` now run beside this one; E4 classifies the modules this step adds.

## Goal and scope

A recursion whose step allocates a choice or a variable is refused by name (step V7). Its lift takes a supply, each fuel level draws from its own position, and so no one finite set of roots supports the family at every fuel; REPORT-V7 F4 believes uniform support is false for it, by inspection. REPORT-V7 P2 proposes support indexed by fuel.

Astra agrees and adds what inclusion alone misses: if support may only grow, two existing roots can still swap meanings between fuels while the sets stay the same. So identity has to be stable, and she gives a first experiment that needs no allocation at all. None of this has been run.

In `CmpF.caseRec` (`Cleap/Bridge/CaseRec.lean`) the present proof raises fuel to `K` under the original assignment, then moves the selection to the final assignment using support at `K`. `K` depends on the branch's witness, which is chosen later. Reversing the order removes the need to know the support at `K` when the branch is built.

This step is by hand, in new modules. The refusal of an allocating step stays.

Parts, in stop order:

- **V8.1** The reordered proof, for the existing rule.
- **V8.2** The rule with support indexed by fuel.
- **V8.3** Stable identity, stated and tested on hand-built families.
- **V8.4** One allocating recursion paired by hand, or the obligation that blocks it.
- **V8.5** (Optional) A telescope of fixed parameters.

Five tasks run beside or after this one: `doc/TASK-E3.md` may move the modules this step imports; add new modules only. `doc/TASK-P9.md` builds read sets and agreement for pairs: use the same names for the same notions. `doc/TASK-P8.md`, `doc/TASK-S9.md`, `doc/TASK-B7.md`.

You may add modules under `Cleap/Bridge/` and tests. Don't change the statements of `CmpF`, `Snd`, `Supp`, `CmpF.caseRec`, `CmpF.caseF`, `CmpF.recNat` or `LetCmp`. Don't edit the generator: the emitter keeps its refusals.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| H1 | The reordering | (1) Get the scrutinee's witness at fuel `i`. Protect its finite support at `i` and the inherited environment while the selected branch's witness is built at `j`. (2) Move the original selection and predecessor to the final assignment with agreement **at `i`** (`csel_agree`). (3) At that fixed assignment, raise the scrutinee to the common fuel by approximation (`csel_approx_succ` or its zero form), and raise the branch with `BodyMono` while its predecessor refines. |
| H2 | What the reordering still needs | A branch theorem that takes the protected set as a parameter; support of the selected predecessor; refinement under the final assignment. State each as a hypothesis of the new proof and say which the present rule's hypotheses give. |
| H3 | First a new proof of the old rule | V8.1 proves the statement of `CmpF.caseRec` again, by H1, beside the original. Only then is the frame generalised. |
| H4 | Support indexed by fuel | Each finite approximation has a finite read set inside its region. Inherited roots are kept apart from private ones. A supply subtree describes every potential private ID without listing them and without an infinite assignment built by choice. |
| H5 | Identity | A site is its source location and its dynamic path of invocations. A shared computation reuses the identity; independent calls get disjoint private regions. Raising fuel keeps the IDs **and the types** of sites already exposed. Inclusion of root sets is not enough and is not the definition. |
| H6 | New roots | Respect the global rules of ownership and typing: a root exposed at a larger fuel is typed in the generated context, and no two regions claim it. |
| H7 | The recogniser | Records "at most one fixed parameter". A telescope of fixed parameters is recognition only if an internal tupling keeps each argument's sharing and demand; until the two tests of V8.5 pass, "the rules don't change for two" is a plan. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| L1 | The statement of `CmpF.caseRec`, proved by H1, with H2's three facts as lemmas | Required for V8.1 |
| L2 | A rule for a recursive scrutinee whose support is a family `X i`, monotone and inside a region, with `CmpF.caseRec` as the constant case | Required for V8.2 |
| L3 | A hand-built family with equal root sets at two fuels in which two roots swap meanings: it satisfies inclusion and fails H5, and pairing with it fails, with the observation named | Required for V8.3 |
| L4 | Stability for one hand-built allocating family: old decisions keep their IDs, types and meaning under refinement | Required for V8.3 |
| L5 | One recursion whose step allocates a binary choice, with its hand-written lift over a supply: `CmpF` and `Snd` against its source by L2 and its `recNat` companion, or the first obligation that blocks it, with the example that shows it is needed | Required for V8.4 |
| L6 | For L5's recursion: uniform support with one finite set fails, as a theorem | Required for V8.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| M1 | Two independent binary choices across two recursive steps | Four histories; each decision observed |
| M2 | One allocating result read twice | The two diagonal histories only |
| M3 | A sibling first exposed at a larger fuel | Every earlier decision kept under refinement, checked decision by decision and not by counting outcomes |
| M4 | `caseHaz` and step V7's four shapes, by L1 | Paired as before |
| M5 | V8.5: a recursion with two fixed parameters, one ignored and failing; and one nondeterministic argument used twice | The ignored argument imposes nothing; the used one is shared once |
| M6 | `#logic_pairing` on L5's recursion | Still refused by name |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] V8.1: L1, M4. V8.2: L2. V8.3: L3, L4, M3.
- [ ] V8.4: L5, L6, M1, M2, M6.
- [ ] No statement of an existing rule changed; the generator untouched.
- [ ] `doc/TRACE.md` gains section 84. `doc/reports/REPORT-V8.md` is added.

## Out of scope

- An emitter for allocating recursion; mutual recursion (Q25).
- Changing how the lift allocates. If H5 can't be met by the present allocation, say exactly where, with the example.
- Pairs (`doc/TASK-P9.md`).

## What to report back

In `doc/reports/REPORT-V8.md`: the status of each criterion and theorem; **design findings** against D34, D38, Q25 and H1–H7, with evidence (this matters most). In particular: whether the reordering worked and what it cost; whether the present allocation by supply position gives H5, or where it fails; what L5 needed beyond L2; how the agreement vocabulary relates to step P9's; and what the emitter would need. Don't edit `doc/DESIGN.md`; propose changes in the report.
