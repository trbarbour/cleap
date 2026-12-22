# Report: step G11 (the closed shared choice, an absent guard, choices among more than two)

22 December 2026 · brief: `doc/TASK-G11.md` · design: `doc/DESIGN.md` D34, D41 (not edited) · trace: `doc/trace/G11.md`

**Status: G11.1, G11.2 and G11.3 done.** G11.4 (choices among more than two) and G11.5 (the report's wording) follow in a second pull request, so that this part can land before step M5, as the brief asks.

`let z := 0 <|> 1; (z, z)` now goes through the public commands alone. Its readable theorem is

```
closedZ.graph_iff : ∀ v, selGraph closedZ.sel closedZ.body () v ↔ ∃ z, (z = 0 ∨ z = 1) ∧ v = (z, z)
```

with soundness, coverage and assembled correctness. Axioms: at most `propext`, `Quot.sound`. No `sorry`.

## 1. What an empty public telescope broke

Less than expected in the theorems, and more in the generators.

- **Theorems: nothing.** The empty public environment `Env.nil` with an empty interface is an instance of the existing statements (`OpenAt.done`, `Dom`, `PubExt`).
- **The joint generator** took the public realisation as the last prefix of the realisation (`realPrefix[m - 1]`), which does not exist for `m = 0`. It is now `Real.nil`.
- **The number generator** opened the source up to the last public position, read as `0` when there was none, so it would have opened one binder too many. It built the coverage claim as a tuple of one equation per input, which is not a term for zero inputs.
- **The reports** said "at the input" and "at each public input" with nothing to name. They now leave the phrase out.
- **Refusals.** The request with no `public` clause was refused. It is now the closed request (Y2). A name that is not a leading unknown is refused as before.

**One consequence to know about.** A user who forgets `public x` used to be told so. Now `#logic_graph q` succeeds, with `x` private, and its report starts "no public input; private unknowns: x". Three older tests that pinned the refusal pin the closed graph instead (`g1bare` in `G1Query`, `pq` in `R4Tests`, `c3q`'s source in `G9Dep`).

## 2. No guard (Y1)

The general theorem is the one with no guard. `graphSound_of_tele` and `graphCovers_of_tele` take any body `e` over the telescope and mention no guard. G9's guarded theorems are the instance whose body is `c &> e`, proved from them with their statements unchanged (T2). So the absent guard is absent in the statement and in the proof: no atom that happens to be true, no identity, no demand.

A program that posts nothing has the same binding and joint meaning (`SourceLevel.joint_of_noGuard`). Its registered source theorem is the binding one, `q.source`. The generator also emits the joint statement, `q.sourceA`, which `#logic_derive_claims` reads.

**T4.** `partialZ` is `(z, failed)`. Its source has no total result (`partialZ_none`) and its run has no answer at any fuel (`partialZ_run`, from `partialZ.source`). `unusedFail` has a failed binding that nothing reads, and has `closedZ`'s graph.

## 3. Decisions, theorems and tests

| Item | Evidence (`Cleap/Bridge/G11Closed.lean`) |
| --- | --- |
| Y3, H1, T1 | `closedZ`: the graph, `soundAt`, `coversAt`, `correct`; `(0, 0)` and `(1, 1)` members and `(0, 1)`, `(1, 0)` excluded, by request; `closedZ_two` by theorem |
| H2 | `closedZ_diagonal` for every result of the graph; `closedZ_obs` for every observation of the source |
| Y4 | `closedInd` has all four pairs (`closedInd_four`, and two by request). The root-duplicating generator is refused: "the shared binding 1 is realised on two roots" |
| G11.2 | `numZ` (a choice over a public number), `numG` (the same with a guard), `closedN` (a closed number, with assembled correctness) |
| Y5, T5 | `zy`: the graph is `∃ z, (z = 0 ∨ z = 1) ∧ ∃ y, v = (z, y)`. A point decision is refused, "ranges over all numbers", and the graph stays: `zy_mem` and `zy_not` use it afterwards |
| T2 | `G10Choice` pins unchanged |
| Registration, rollback | `E5Fixtures/ClosedGraph.lean`: the four commands without a guard or a public binder |

## 4. Can the number route and the joint route share the choice entry?

They share two of three layers now, and could share the third.

- **Shared: the readable theorem.** Both routes give `∃ z, (z = a ∨ z = b) ∧ …` through the same reader (`emitGraphIffNested`, `sread_choice_nat`). G11.2 needed one change in the number route: to pass the private bindings' names.
- **Shared: the recognition of the leading bindings.**
- **Not shared: the evidence.** The number route proves soundness and coverage by its own pairing rules, applied to the source term, and these already covered a shared choice. The joint route proves them through the telescope's choice entry. The telescope theorems hold for any result type, so a number result could use them. The obstacle is in the generator: the number route reduces the program until `choice2` is gone, and the joint readers recognise the choice by that name.

There is no need to join them now. Each covers programs the other does not: the number route has calls and recursion, the joint route has pairs.

## 5. Deviations and choices

- **D1.** Three files outside the brief's list changed. `GraphGenPair.lean` holds the joint route's requests, so G11.1 cannot be done without it. `Cleap/Meta/PairGen.lean` has the lookup of the source theorem for the assembled claims (one function). `G1Query`, `R4Tests` and `G9Dep` have the moved pins.
- **D2.** A guardless query whose leading bindings are all `free` keeps its older source theorem (the field-by-field rule). It has a graph now, and no assembled claims, as before.
- **C1.** A closed request with two or more private numbers and no choice gets the nested readable form. With a public input the same shape is still refused, "two private unknowns", as step E10 pinned.
- **C2.** A failed field is served in a pair's result, so T4 can be stated. Its readable theorem is not generated, and the report gives the reason.
- **Y9.** Nothing in these parts changed the reduction around `choice2`.
