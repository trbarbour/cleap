# Task brief: step F1 (fairness and cost)

16 December 2026 · Drafted by Claude for Timothy Barbour, with design advice from Fable · Follows `doc/ADOPTION.md` F1, `doc/DESIGN.md` L4, L7, L19, D23, D33, Q18, and `doc/reports/REPORT-E1.md`

## Goal and scope

L19 asks for effective convergence: under a stated fair schedule in which every resource grows, each finitely derivable answer is eventually covered, and a run that ran out of a resource never establishes absence. Today the iterative search (`Refining.search`, `KicsLean/Accumulated.lean`) grows the fuel as 1, 2, 4, … with a **constant** node budget per round. D23 calls that budget a stopgap: a finite answer behind a growing competing branch is never reached. This step states the resources and their order, adds a fair schedule beside the old one, proves that it discovers every finitely derivable answer of a program with bounded branching, exhibits the counterexamples, and proves one cost theorem in which logical work is measured, not fuel.

What exists (checked against the code):

* One strategy only: `bfs` in `KicsLean/Search.lean`, a FIFO queue of decision maps. A node is one `probe`, which re-walks the term from its root. There is no depth-first search and no `strategy` parameter, despite DESIGN's search section.
* Fuel is narrowing depth, not work. Lifted functions recurse structurally over constructors for free; fuel is spent only when a hole is expanded (`atLeast d y` with ground `d` succeeds at fuel 1 for any `d`).
* `Refining.searchAt_stable` (`Proofs.lean`): a round with no narrowing cut is repeated exactly at every larger fuel with the same budget, even when it was budget-cut. So "never at any fuel" results reduce to finitely many `decide` checks.
* `Good` does not bound the arity of a choice, so no existing invariant bounds branching.
* The source language of S1 has no recursion and no free variables, so fairness is vacuous there. Source-level statements exist only through S2's paired examples and R1's `answers_iff` theorems.

In order, so that an implementer can stop after any part:

0. **F1.0. Vocabulary and scheduler.** `Stage := { fuel nodes : Nat }` with the componentwise order; `searchStages` (the accumulated search over any list of stages, with D23's reporting and stop rule); `fairStages base k` (stage `j` has fuel `2^j` and nodes `base * 2^j`); `Refining.searchFair`. Statements `Derivation`, `BoundedBranching`. A proof that the old `searchRounds` is the constant-budget instance. `Refining.search` is not changed.
1. **F1.1. Examples.** `behind2` (the growing competitor), `conj` (the conjunction), the 2×2 resource test, and a single round that is not monotone in fuel at fixed nodes.
2. **F1.2. Soundness and E2 for stages.** Membership, soundness, instances, `search_complete`, `search_exact` and `covers_iff` for `searchStages`; coverage is monotone in the stage list (prefix).
3. **F1.3. Fair discovery.** The FIFO index bound under bounded branching, persistence of a derivation at larger fuel, the stage-abstract theorem and its `fairStages` instance with a computable stage bound; the link to `answers` under finite rounds; the wide-choice control showing the hypothesis is needed.
4. **F1.4. Cost.** A ticked twin of plain addition, the inspection count in both modes against recursion fuel and nodes, and the replay bound of the fair schedule.
5. **F1.5. Depth-first contrast.** A test-only `dfs` and its observed failures on `behind2` and `conj`; documented guarantees.
6. **F1.6. Measurements and documents.** `perRound` pins and repeated work for the fair runs; DESIGN D23, Q18, L19, L7 updated; TRACE; report.

Suggested PRs: F1.0–F1.1, then F1.2–F1.3, then F1.4–F1.6. **If time runs out, stop in the order above, but do F1.4 no later than after F1.3**, since a cost theorem is required evidence for the unit.

## Inputs

- **Plan and design:** `doc/ADOPTION.md` F1; `doc/DESIGN.md` L4, L7, L17–L19, D12, D23, D33, Q18.
- **Code:** `KicsLean/Search.lean` (`bfs`, `searchAt`, `Result.nodes`), `KicsLean/Accumulated.lean` (`searchRounds`, `FromRounds`, `searchRounds_stop`, `Refining.search_complete`), `KicsLean/Proofs.lean` (`searchAt_stable`, `bfs_covers`, `searchAt_complete`), `KicsLean/OpenAnswer.lean` (`Covers`, `Refining.covers_iff`), `KicsLean/MonoSem.lean`, `KicsLean/SemLemmas.lean` (`need`, `add.L_complete`), `Cleap/Tests/SumTo.lean`, `Cleap/Tests/OpenAnswer.lean` (`starved`, `fed`), `Bench.lean`.
- **Lean:** 4.25.0, core only. `lake build --wfail`, `lake test` and every check in `doc/CHECKS.md` keep passing.

## Rules

- Theorems use at most `propext` and `Quot.sound` (L13). Pin headline theorems with `#guard_msgs` on `#print axioms`.
- No `sorry`, `native_decide`, axioms or placeholder axioms. Check C1 forbids some words even in comments; in particular, don't name the componentwise order with its usual two-word name.
- New files only (K3). Don't change `Refining.search`, its pins, or the shape of generated code.
- Concrete numbers are found by `#eval` and pinned by `decide +kernel`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | What "finitely derivable" means | At the target: `Derivation P n d x`, a path of length `d` from the root through `children` at fuel `n` ending in a value. The scheduling theorem is about derivations. The link to the denotation `answers` holds for good programs whose round at that fuel is finite (some budget gives no budget cut), via `bfs_covers`. Source-level corollaries only where a paired theorem exists, labelled example-specific. |
| K2 | Which fair schedule | Coupled: stage `j` has fuel `2^j` and nodes `base * 2^j` (Q18's candidate). The discovery theorem is stated over any stage list whose fuel and nodes both grow without bound, then instantiated. Replay cost is geometric. Dovetailing over (fuel, nodes) pairs is the fallback if the FIFO bound fails (risk 1). |
| K3 | Files | New: `KicsLean/Fair.lean`, `KicsLean/FairSound.lean`, `KicsLean/Levels.lean`, `KicsLean/Cost.lean`, `KicsLean/DepthFirst.lean`, `Cleap/Tests/Fairness.lean`, `Cleap/Tests/Cost.lean`. Untouched: `Search.lean`, `Accumulated.lean`, `Completeness.lean`. |
| K4 | The default search | `Refining.search` keeps its meaning and pins. Making the fair schedule the default is a later, separate PR (pins change). |
| K5 | Bounded branching | An explicit hypothesis `BoundedBranching A P`: at every fuel, every node has at most `A` children. Proved by hand for the examples through a small structural predicate on `N.L` and `Bool.L`. Generated per function: future work. |
| K6 | Finite rounds | An explicit hypothesis of the denotational corollary only. Unconditional termination of the path that `Completes.simulate` follows is a stretch goal, otherwise a named open question beside Q18. |
| K7 | Observation preserved | `Covers` of the accumulated result: monotone in the stage list, sound, exact when the flags say exhaustive. Flags, node counts, order and multiplicity are not preserved (D33). |
| K8 | Stop rule | A stage stops the search only when it has no narrowing cut, no budget cut and nothing undecided. |
| K9 | Cost | Measured by a ticked twin (`addT : N → N → N × Nat`); fuel is never reported as cost. |
| K10 | Depth-first | Test-only `dfs`, in a file marked as not a public interface. Its failure for every `k` is stated as observed, not proved. |
| K11 | ∀-fuel negatives | Finitely many `decide +kernel` rounds, then `searchAt_stable`. |
| K12 | Third resource | No solver allowance yet (no theory produces `undecided`); `Stage` is a structure so one can be added. |

## Theorems and tests

| Id | Statement | Part |
| --- | --- | --- |
| T0 | `searchFair` agrees with `search` on answers and exhaustiveness for `positive`, `sumTo 3` and `q`; `searchRounds` is `searchStages` at constant nodes | F1.0 |
| T1 | 2×2 on one program: enough fuel, few nodes gives a budget cut only; little fuel, enough nodes gives a narrowing cut only; both enough is exhaustive; neither sets both flags | F1.1 |
| T2 | A round that loses an answer when fuel rises at fixed nodes, while the accumulated result keeps it | F1.1 |
| T3 | `behind2 4` (a never-succeeding branch over a free variable `<|>` `add y 0 =:= 4 &> 1`): `1` is never covered by `search k 16` for any `k`; `answers (behind2 4) 1` search-free; the answer branch alone fits in 16 nodes; `searchFair` covers it at stage 5 | F1.1 |
| T4 | `conj` (`x := 0 <|> 1`, a free `y`, the left case never succeeds on `y`, the right succeeds at once): `1` is covered at every stage; no stage is exhaustive. Records that pull-tabbing with breadth-first search has no goal order, so this is hard only for depth-first | F1.1 |
| T5 | `search_exact` and `covers_iff` restated for `searchStages`; `SumTo.covers_iff` over `searchFair` | F1.2 |
| T6 | Fair discovery: under `BoundedBranching A P`, a derivation of length `d` at fuel `n` is covered by the first stage with fuel `≥ n` and nodes `≥ w A d` (`w A 0 = 0`, `w A (d+1) = A * (w A d + 1)`), or by an earlier exhaustive stage; instance on `behind2` with the computed bound beside the observed stage 5 | F1.3 |
| T7 | Wide-choice control: a choice whose arity is the fuel; the coupled schedule misses its level-2 answer, so `BoundedBranching` is necessary | F1.3 |
| T8 | C1 `(addT a b).1 = add a b`; C2 `(addT a b).2 = toVal a + 1`; C3 ground mode needs fuel `c` (constant, measured); C4 narrowing mode: a hole valued `a` succeeds iff fuel `≥ a + 1`; C5 `need σ x ≤` inspections; C6 nodes are 1 for the ground query and grow for `sumTo`; replay bound `Σ nodes ≤ base * (2^(k+1) - 1)` | F1.4 |
| T9 | `dfs` under the coupled schedule misses `behind2`'s and `conj`'s answer for `k ≤ 7` and finds it once the budget outgrows the left branch | F1.5 |
| T10 | `perRound` pins for the fair runs; repeated work (sum minus last stage) computed from them; `lake exe bench` timing and peak memory reported, not pinned | F1.6 |

## Acceptance criteria

- [ ] `lake build --wfail` and every check pass.
- [ ] T0–T10 for the parts done, with axioms pinned.
- [ ] `doc/TRACE.md` gains a section for F1; DESIGN D23, Q18, L19 and L7 updated with what is proved and what stays open.
- [ ] `doc/reports/REPORT-F1.md` is written.

## Out of scope

- Recursion or free variables in the source language (the next source slice).
- Unconditional path termination (stretch, K6).
- Generated `BoundedBranching` lemmas and a capability row for them.
- A public depth-first search, or a worklist generalisation with strategy-independent proofs.
- Parallel search (D25), solver allowances and theories (C1), incremental instead of restart search.
- Changing `Refining.search`'s default (K4).

## Risks

1. **The FIFO index bound.** The two-list queue makes the invariant fiddly. Fallback: prove existence only (some budget visits every node reachable at a fixed fuel), use a dovetailing schedule, and record the downgrade.
2. **Kernel `decide` cost** on `behind2` at large fuel and nodes. Keep `d` small.
3. **Forbidden words** in comments about orders and answers.
4. **Generated fuel constants** differ by definition shape. Measure before stating C3 and C4.
5. **The early stop** inside the discovery theorem is easy to forget: an earlier exhaustive stage must already cover the answer (stability plus `bfs_covers`).
6. **Drift from E2.** Copying `Accumulated.lean` risks two diverging proofs. Prefer proving that the old function is the constant-stage case, and derive from the new theorems where cheap.
