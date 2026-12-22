# Task brief: step G11 (the closed shared choice, an absent guard, then choices among more than two)

21 December 2026 (second round) · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V20-M4-G10-A5-P19-E13-I7-I8-I9.md` (section 4, G10), and `doc/DESIGN.md` D34

**Near the root:** none expected; `Cleap/Bridge/GraphGen.lean`, the telescope and the joint readers. `doc/TASK-M5.md` also edits `GraphGen.lean`: land this step's G11.1 first if both are ready.

## Goal and scope

G10 generates the shared choice for a query with a guard over a public pair. The simplest program of the kind, `let z := 0 <|> 1; (z, z)`, isn't served.

Parts, in stop order:

- **G11.1** An empty public telescope and no guard: the closed `(z, z)`.
- **G11.2** A choice between numbers with no guard, in the number route.
- **G11.3** An unconstrained private number beside the choice.
- **G11.4** Choices among more than two, as a tree.
- **G11.5** The report's wording.

You may edit `Cleap/Bridge/GraphGen.lean`, `GraphTele.lean`, `PairEnvKit.lean`, `ChoicePick.lean`, `ChoiceBind.lean`, `GraphDecide.lean`, `Cleap/Meta/PairEnvEmit.lean`, and new `Cleap/Bridge/G11*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run on `main` at `2be31e9`:

- `#logic_graph` on the closed `(z, z)`, on a closed `z`, and on `(z, y)` with `y` private: each refused, "a request with no public binder is a closed request, which this command does not serve".
- On `let x := free; let z := x <|> succ x; z` with `x` public: the graph is stated over the source term, and `graph_iff` isn't generated ("a result that is not built from the inputs (`choice`)"). So the number route lacks shared choice too, guard or no guard.
- In Lean: `(∃ z, (z = 0 ∨ z = 1) ∧ r = (z, z)) ↔ r = (0, 0) ∨ r = (1, 1)`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Y1 | No guard | The empty conjunction. It costs no evaluation, no fresh identity and no demand; it is never an atom that happens to be true. Tested on a partial result: a query with no guard whose result is partial has the same answers as its run. |
| Y2 | No public binder | The public telescope is empty and the graph is a predicate on the result alone. The command takes no `public` clause then; the older refusal stays for a request that names a binder that isn't there. |
| Y3 | Statement | `closedZ.graph_iff : … ↔ ∃ z, (z = 0 ∨ z = 1) ∧ v = (z, z)`, with the exclusion of `(0, 1)` and `(1, 0)` and the two members by request. |
| Y4 | Control and mutant | Two independent choices admit all four pairs. The generator that gives the second read its own root is caught, also with no guard to help. |
| Y5 | A private number with no bound | The graph is generated. A decision on a point is refused with its reason when no finite split decides it, and the graph stays. |
| Y6 | More than two | `a <|> b <|> c` keeps its binary tree, one root for each decision. An alternative may be a choice entry. The roots reserved for the tree are told apart from the decisions demanded on a path. |
| Y7 | Reassociation | Both associations of three have the same readable graph up to the generated equivalence. Nothing else is claimed equal: not the roots, the order of answers, or the fuel. |
| Y8 | Wording | "Private bindings", with free, deterministic and choice bindings listed apart. The number of choice roots is counted from the table. A deterministic binding isn't a dimension of search. |
| Y9 | Guard order | CG1 stays a line check. The shape readers are tested directly on refused expressions, and one cold run is made after any change to reduction around `choice2`. |

## Theorems

| # | Statement |
| --- | --- |
| H1 | Generated: Y3, with soundness and coverage by the public assembler. |
| H2 | The diagonal law for every total result of the closed query. |
| H3 | For a tree of choices: agreement off its footprint, freshness, and one value for all reads. |

## Tests

| Id | Test |
| --- | --- |
| T1 | Y3 and Y4 by theorem and by request. |
| T2 | The guarded clients of G10: statements unchanged. |
| T3 | Both associations of three; duplicate alternatives; an unused alternative that fails; a nested choice that reads an earlier binding. |
| T4 | Y1 on a partial result. |
| T5 | Y5: `(z, y)`. |

## Acceptance criteria

1. The closed query goes through public commands only.
2. Axioms: `propext`, `Quot.sound`. No `sorry`; `partial def` in metaprogram code only.

## Out of scope

Choice under a lambda; choices of functions; a private pair.

## What to report back

`doc/reports/REPORT-G11.md`, and the entry `doc/trace/G11.md`: what an empty telescope broke; whether the number route and the joint route can share the choice entry.
