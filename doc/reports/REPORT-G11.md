# Report: step G11 (the closed shared choice, an absent guard, choices among more than two)

22 December 2026 · brief: `doc/TASK-G11.md` · design: `doc/DESIGN.md` D34, D41 (not edited) · trace: `doc/trace/G11.md`

**Status: all five parts done.** G11.1 to G11.3 landed first (PR 296), so that they could precede step M5, as the brief asks. G11.4 and G11.5 are the second pull request (§5, §6).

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
| T2 | `G10Choice` statements and pins unchanged, except its refusal of three alternatives, which G11.4 now serves |
| Registration, rollback | `E5Fixtures/ClosedGraph.lean`: the four commands without a guard or a public binder |

## 4. Can the number route and the joint route share the choice entry?

They share two of three layers now, and could share the third.

- **Shared: the readable theorem.** Both routes give `∃ z, (z = a ∨ z = b) ∧ …` through the same reader (`emitGraphIffNested`, `sread_choice_nat`). G11.2 needed one change in the number route: to pass the private bindings' names.
- **Shared: the recognition of the leading bindings.**
- **Not shared: the evidence.** The number route proves soundness and coverage by its own pairing rules, applied to the source term, and these already covered a shared choice. The joint route proves them through the telescope's choice entry. The telescope theorems hold for any result type, so a number result could use them. The obstacle is in the generator: the number route reduces the program until `choice2` is gone, and the joint readers recognise the choice by that name.

There is no need to join them now. Each covers programs the other does not: the number route has calls and recursion, the joint route has pairs.

## 5. Choices among more than two (G11.4)

`let z := 0 <|> 1 <|> 2; (z, z)` has the readable theorem `∃ z, (z = 0 ∨ z = 1 ∨ z = 2) ∧ v = (z, z)`, on the joint route and on the number route, with the claims. G10's query of three alternatives under a guard (`nary`), which was refused, is served.

- **One entry, a tree.** `ChoicePick.Alts` follows the source's binary tree: a leaf is a deterministic alternative, a node is a binary choice on a root of its own. The telescope and the realisation have one entry each for a tree (`Tele.tree`, `Real.tree`). The binary entries of step G10 are the tree with one node, and G10's statements did not change (T2).
- **Reserved and demanded (Y6).** `Alts.roots` lists the roots of every decision. `Alts.demanded σ` lists those on the path that `σ` takes. The agreement law asks only for the demanded ones (`val_congr_demanded`), so a root on a path not taken may hold anything.
- **H3.** One value for all reads: the telescope's environment holds one value for the binding (`tree_one_value`). Freshness: realising a value changes no root outside the tree (`asg_off`).
- **Reassociation (Y7).** `tri_same` proves the two readable graphs equal from the two generated theorems and `or_assoc`. Nothing is claimed of the roots, the order of answers or the fuel.
- **A failing alternative (T3)** contributes no disjunct. If every alternative fails, no readable theorem is generated: a result that does not read the choice still exists, and `∃ z` over no numbers would deny it. The claims stay over the joint form (`failAll`).
- **Nested, over an earlier binding (T3).** `nest` is `let a := 0 <|> 1; let z := a <|> a + 1 <|> 0; (z, a)`: `(2, 1)` is a member and `(2, 0)` is excluded.

| Item | Evidence (`Cleap/Bridge/G11Tree.lean`) |
| --- | --- |
| Y6, H3 | `tree_path`, `tree_off`, `tree_one_value`, `tree_fresh` |
| Y7, T3 | `triR`, `triL`, `tri_same` |
| T3 | `dup_two`; `failIn`, `failUnused`, `failAll`; `nest`, `nestDet` |
| Mutant | `triM`: a second read on a root of its own is refused; the retry without it succeeds |
| Y9 | `jnodeRead` on one good tree and five wrong ones, each refused with its reason |

**A limit.** With a deterministic binding between a `free` one and the choice (`nestDet`), the claims are generated over the joint form, with no readable theorem. The reader of leading private binders stops at a deterministic one, as before this step.

## 6. The report's wording (G11.5)

The short report now says, for example, `private bindings: free y; deterministic d; choice z (2 roots)`. It was `private unknowns: …; shared choices: …`, which left deterministic bindings out and also a `free` binding after a choice. The number of roots is counted from the sites that the lifter allocated in the program. A binding is called deterministic when its value reads neither the supply nor the fuel level, so it allocates nothing. Any other binding, such as a call, is listed as `other`.

`#logic_graph_decide` counted "decision(s)" where it meant ways to resolve the choices. It now says "case(s)", and counts the alternatives.

## 7. Deviations and choices

- **D1.** Three files outside the brief's list changed. `GraphGenPair.lean` holds the joint route's requests, so G11.1 cannot be done without it. `Cleap/Meta/PairGen.lean` has the lookup of the source theorem for the assembled claims (one function). `G1Query`, `R4Tests` and `G9Dep` have the moved pins.
- **D2.** A guardless query whose leading bindings are all `free` keeps its older source theorem (the field-by-field rule). It has a graph now, and no assembled claims, as before.
- **C1.** A closed request with two or more private numbers and no choice gets the nested readable form. With a public input the same shape is still refused, "two private unknowns", as step E10 pinned.
- **C2.** A failed field is served in a pair's result, so T4 can be stated. Its readable theorem is not generated, and the report gives the reason.
- **Y9.** G11.4 changed the reduction around `choice2` (`reduceKeepChoice` now keeps a choice inside an alternative), so its pull request gets one cold run.
- **C3.** `Cleap/Bridge/GraphRead.lean` changed too (the readable law for a tree). It is outside the brief's list.
