# Report: step G12 (a binding that always fails, and which query has which claims)

22 December 2026 · brief: `doc/TASK-G12.md` · design: `doc/DESIGN.md` D34 (not edited) · trace: `doc/trace/G12.md`

**Status: all five parts done, in one pull request.** Axioms: at most `propext`, `Quot.sound`. No `sorry`.

`(y, y)` beside a binding whose every alternative fails now has the readable theorem that G11 refused:

```
failAll.graph_iff : ∀ v, selGraph failAll.sel failAll.body () v ↔ ∃ y, (y = 0 ∨ y = 1) ∧ v = (y, y)
```

`(y, z)`, which reads the failing `z`, has `… ↔ False`. "No result" is a theorem, and "no readable graph" stays a refusal with a reason (Y4).

## 1. Which kinds have a graph and no point decision, and why

Four of the 40 kinds: **a pair result with a `free` private binding**, closed or with a public input, with or without a guard. Their readable theorem has the form `∃ y : Nat, … ∧ v = (y, y)`, and `y` ranges over all numbers. `#logic_graph_decide` decides a point by splitting finitely many cases, which come from shared choices. It refuses this form and names the unknown.

A **number** result with a `free` private binding is decided. Its result is that unknown, so the reader eliminates the quantifier (`∃ y, x ≤ y ∧ v = y` is `x ≤ v`), and what is left is arithmetic on given numbers.

A point could be decided for the four kinds too: when a field of the result is `y` itself, the requested value determines `y`. That is a value rule, and `doc/TASK-M6.md` owns those.

## 2. The table (G12.4)

`#logic_claims_table` runs the generators on one representative of each kind and prints pairing, readable graph, assembled claims and point decision. The kind is read off the query. A list with a kind missing or repeated is refused. The checked-in copy is the expected message in `Cleap/Bridge/G12Table.lean`, so a build fails if they differ. A representative stands for its kind: another query of the same kind can be refused for a construct that the kinds don't describe.

A closed query with no private binding can have a guard too: an atom over no variable, written with `Logic.atom`. The command also refuses a representative that has generated theorems already, since those could be for another input or result.

| What the table shows | Kinds |
| --- | --- |
| Everything | 22 of 40 |
| Graph and point, no claims | closed numbers with no guard, whose private bindings are none, deterministic or always failing; public pairs with no guard, whose private bindings are none or always failing |
| Graph and claims, no point | pairs with a `free` binding and a guard |
| Graph only | pairs with a `free` binding and no guard |
| Graph, claims and point, no pairing | public numbers with a `free` binding or a choice, no guard (the representatives don't read the input) |
| No graph | closed pairs: none (both), deterministic (both), choice with a guard, always failing (both) |

**A finding outside this step's files.** Four kinds (pairs with no guard, with no choice and no deterministic binding: closed `free`; public with none, `free` or always failing) have a registered source theorem, a graph, soundness and coverage, but `#logic_derive_claims` replies "no source theorem registered as `source`, and no soundness half". Their source theorem is `SourceLevel`, from the older closed rule, and the assembly in `Cleap/Meta/PairGen.lean` looks only for the joint one. **P1**: let the assembly accept it, through `SourceLevel.joint_of_noGuard`, which G11 proved.

**Against the reports (T4).**

| Statement | Now |
| --- | --- |
| REPORT-G11 §7 C1: two private numbers with a public input are refused | Overtaken by step M5: `sum2` is served, when the result is their sum |
| REPORT-G11 §7 D2: a guardless query with only `free` bindings has a graph and no assembled claims | Still so; the finding above |
| REPORT-G11 §5: every alternative fails, no readable theorem | Served (this step) |
| REPORT-G11 §5: a deterministic binding between a `free` one and a choice, no readable theorem | Served (this step) |
| REPORT-G11 §3 Y5: a private number with no bound, point refused | Still so (§1) |

## 3. The undefined binding (G12.1, G12.2)

- **The rule (H1).** `sread_undef`: where `e` derives only `⊥`, `let z := e; t` is `t` at `z := ⊥`. No quantifier is written. A guard over `⊥` does not hold, and a result that contains `⊥` is no total value.
- **Recognition (Y2).** `failed`, and a choice both of whose sides are recognised. `let z := failed; let w := z <|> z` is not recognised, and `w` keeps the refusal of a choice whose alternatives are not numbers.
- **A demand on one branch (Y3, T2).** The reader now goes into a choice and a case in the body, and states a disjunction with one side per branch. A side that needs the undefined value has no results and is left out of the statement. `branch_seven` proves the result is exactly 7.
- **The mutants (T2).** A reader that drops `z` states a graph with the extra result 0. One that quantifies over the numbers of `z` states an empty graph. The proof of each is refused by the kernel, and `drop_false` and `quantify_false` prove the two statements false. The retry without a mutant succeeds.
- **Laziness.** `succ ⊥` is a successor, so a `match` on it takes the successor branch, and a result that doesn't read the predecessor stays (`lazySucc`).

## 4. One description, two routes (G12.3)

- **The description** is `List Binding`: the name in the source, the class, and for a choice its tree with the reserved root of each decision. It is read off the lifted program, before the source term is reduced.
- **What it states.** `Realises S ks t`: the open term `t` begins with bindings of those kinds, on those roots, typed so by the query's context. Each route proves it in its own way: the joint route from its telescope (`Tele.realises`), the number route from its source term.
- **By request.** `#logic_graph_bindings q` emits `q.bindings` and `q.bindingsRead`. It is not part of `#logic_graph`, so the declarations of existing queries are unchanged.
- **H2.** Two theorems, for the two senses in which both routes read a program:
  - `graph_routes_same`: on one open term with a number result, the two routes' queries are the same relation, at every valuation where both decode the public roots alike. `routes_same` applies it at every number.
  - `graph_diag`: a pair program that ends in `(e, e)` and the number program that ends in `e`, with the same bindings, guards, choices and cases. The pair's graph, projected to `v ↦ (v, v)`, is the number's graph. `all_same` applies it to one program with all four classes of binding.

## 5. A deterministic binding between an unknown and a choice (G12.5)

The reader passes a deterministic binding by its value. `nestDet` has `∃ y z, (z = y ∨ z = y + 1 ∨ z = y + 2) ∧ v = (z, y)`, on both routes.

## 6. Refusals (acceptance criterion 1)

The readers return `Except Refusal _`, and `Refusal` (`Cleap/Bridge/G12Reason.lean`) is an inductive type with one constructor per reason. A refusal outside the list doesn't typecheck. The messages are unchanged.

## 7. Deviations and choices

- **D1.** T2's program as a `match` whose successor branch ignores the predecessor is refused before the graph, by the pairing (V4's case table). T2 is stated with a guard on each alternative (`branch`) and with a `match` whose successor branch reads the predecessor (`cased`). `matched` pinned the refusal. *Since step A7* the pairing has a row for this shape: `matched` gets its graph, exactly `7` (`matched_seven`).
- **D2.** Three files outside the brief's list changed. `GraphDecide.lean`: a request on a graph without a choice failed when simplification alone closed the goal. `Audit/Library.lean`: the inventory entries of the new modules. `scripts/checks.d/100-E9-test-options.sh`: it now also guards the option that selects a mutant reader.
- **D3 (T5).** Expected messages changed in three older test modules. In `G11Tree`, the two refusals that are now served. In `G11Closed` and `G9Client`, one line each: `failed` is listed as "always failing" and no longer as "deterministic".
- **C1.** A branch in the body is read only after a shared choice or an always failing binding. After `free` bindings alone, a choice or a case in the body keeps its refusal (`freeOnly`; step E10's pins).
- **C2.** A choice in which one side fails is still a choice (T3): its number is given by the side that doesn't.

## 8. Proposals

- **P1.** The claims assembly accepts the closed rule's source theorem (§2). It would complete four kinds of the table.
- **P2.** A point decision where a field of the result is the private unknown (§1), with step M6's value rules.
