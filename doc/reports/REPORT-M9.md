# Report: step M9 (the splitter corrected, and a refutation by cases)

23 December 2026 · brief: `doc/TASK-M9.md` (PR 353) · new module: `Cleap/Bridge/M9Cases.lean` · client: `M9Client.lean` · tests: `M9Tests.lean` · trace: `doc/trace/M9.md`

**Status: M9.1 to M9.4 complete. T1 to T7 pass, T3 to T7 through the public commands.**
- **Near the root:** nothing changed.
- **Axioms:** `propext` and `Quot.sound` only, pinned in `M9Tests`.
- **Lean 4.36.0:** the step was written on 4.25.0 and brought over after the port. No proof and no reply changed. `search_found` used no axiom and now uses `propext`, since core's `l[i]?` does, which M8's check of a cycle reads its edges with.

## 1. What the replies say now

`5 ≤ a + b` with both at most 1, which M8 left undecided:

```
certified: no result at this input, by the rule guardsClash (tree guardsClash(tree of 7 nodes, 6 cases refuted); every total output excluded)
reason: every case is refuted:
  guard 1 lacks 5 at a = 0 and b = 0, shared between two private unknowns in 6 ways, each refuted:
    guard 2 fails at a = 5 and b = 0 and above
    guard 2 fails at a = 4 and b = 1 and above
    …
```

A result `a` with `5 ≤ b + c`, `b ≤ a`, `c ≤ a`, asked for the value 2; 3 is a result, with `b = 3` and `c = 2`:

```
certified: this value is excluded, by the rule valueClash (tree valueClash(tree of 7 nodes, 6 cases refuted); witnessed at the canonical valuation of the input)
reason: with the value for the result, every case is refuted:
  guard 1 lacks 5 at a = 2, b = 0 and c = 0, shared between two private unknowns in 6 ways, each refuted:
    the value fails at a = 5, b = 5 and c = 0 and above
    …
```

`100 ≤ a + b` with both at most 90, and `2a = 2b + 1` with a table that has no rule for it:

```
reason: undecided: guard 1 lacks 100 at a = 0 and b = 0; to share that between two private unknowns, the one tried first is raised by 0 to 100, which is 101 ways, and at most 64 are tried (1 case left open)

reason: undecided: still climbing after 200 steps towards numbers that satisfy the guards
beside the table: the rule parity, which is not in the table, finds no result at this input
```

## 2. Sizes of the trees on the test programs

| Program | Input | Nodes | Cases refuted |
| --- | --- | --- | --- |
| `5 ≤ a + b`, `a ≤ 1`, `b ≤ 1` | | 7 | 6 |
| `2 ≤ a + b`, `2 ≤ c + d`, `a + c ≤ 1`, `b + d ≤ 1` | | 7 | 5 |
| The same with 13 and 12 | | none: 100 points used up, 13 cases left | |
| `2c + 2d = 2k + 1` | `k = 6` | 9 | 8 |
| | `k = 40` | 43 | 42 |

In a tree with one split the number of cases is the number of ways. A tree is small because each case climbs first: in the second program two of the three cases of the first guard clash at once, and only the middle one is shared out again.

## 3. Findings

**F1. The tree is a list.** A tree of cases is written as its nodes, each before its children. The check keeps the points still to be refuted and takes one for each node. A split puts its own cases, which the check computes, in front. The list is the order in which the search visits them, so the search writes its certificate as it goes, and that this checks is a short induction (`search_refuted`). A mutual inductive type for tree and children, as in the brief's appendix, would need its own equality test, reader and printer. The properties of D4 are the same: a case left out, one too many, or two exchanged is refused.

**F2. The library's search isn't exact everywhere any more, and it says so.** Until M8, "nothing found" by the rules `guardsClash`, `valueClash` and `alternatives` proved that no certificate of theirs existed, at every input. A tree has a budget, so that is lost where the search is left open. It is kept, with a proof, where no guard pushes up two unknowns or where the search ended with an answer (`settled_exact`). Elsewhere the reply names the search that isn't exact, as it already does for `freeN`. The wording of the checker in seven pinned messages changed for this.

**F3. A cycle through the value's equation alone would have added nothing.** The equation of a value is a difference only where the result reads one private unknown once. There step M7.1 already puts the number in place and climbs, which finds every such cycle. What it can't do is share out a guard under the value, as in the second example above. So M9.3 is the same tree with the two inequalities beside the guards, and a cycle may stand at its leaves. The search for a tree under the value also finds members, and those are used (`leastOrShared?`): otherwise 1 and 2 would be excluded there and 3 left open.

**F4. A cycle at a leaf is rarely needed.** A bound reached before is an edge from zero, so a cycle through it passes an upper bound, and the climb meets that bound first. The cycle is for a climb that runs out of its 200 steps. The tests check such leaves by hand-written certificates (`t2_cycle`).

**F5. The larger coefficient first would have broken acceptance criterion 1.** See section 4.

## 4. Choices made, and disagreements

- **D2 against criterion 1.** D2 shares out first the unknown with fewer ways; criterion 1 forbids a change of any witness given before. I compared both rules with M8's search on 20,000 random systems (2 to 4 unknowns, 1 to 5 guards, coefficients −3 to 2). With D2 as written, 3 of 12,570 witnesses were lost and 25 were others, because the lists differ in points that lie above another one of the list, and because the budget is spent in another order. The trees were 1% smaller. So the second unknown is shared out only where the first has too many ways. With that no witness changed and none was lost, and T1's result holds: where a coefficient stands doesn't decide whether there is an answer.
- **`64 ≤ a + b` had a witness and is now undecided**, as T1 asks: it has 65 ways. This is the one kind of witness that is lost (P1).
- **The review's own example has an answer without the pending case**, since `100 ≤ c + 100a` has two ways by `a`. `t1_pending` has a system where the pending case is needed.
- **A tree is under the rule `guardsClash`**, beside the clash and the cycle, and `valueTree` under `valueClash`. No table has to change.
- **A tree that is one leaf isn't accepted as a tree.** It is a clash or a cycle, which have their own certificates.
- **The rule left out** is looked for among `parity` and `freeN`, for at most eight constraints on four private numbers. It is shown beside the reason, on its own line, and the reply's status stays the table's.
- **At most 12 nodes of a tree are shown**, with the number of the others. The certificate in the reply is whole.

## 5. What remains undecided, and why

On the 20,000 random systems: 12,577 have numbers, 4,192 are refuted by a clash or a cycle at the root, 172 by a tree, and 3,059 are left open. The first reasons:

| Reason | Systems |
| --- | --- |
| A guard pushes up three unknowns or more | 2,264 |
| Still climbing | 460 |
| More than 64 ways | 212 |
| 100 points used up | 123 |

Such systems aren't typical programs; half of their coefficients are negative. The order of the reasons is what they show.

One of the test programs is left open though it has no result: `1 ≤ a + b`, `c + a ≤ d`, `d + b ≤ c`. In each case `a` or `b` is at least 1, so `c` and `d` push each other up without end. But `c + a ≤ d` is no difference, so no cycle is found (P2).

## 6. Pinned replies that changed

| Where | Before | Now |
| --- | --- | --- |
| `M8Tests` `t6`, `t6_all`, and the reply for `5 ≤ a + b` | undecided | no result, with the tree |
| `M8Tests`, two replies left open | "lacks 100 …"; "pushes up two or more …" | the three numbers and the cases left; "three or more" |
| `M7Tests`, `M8Tests` (`2a = 2b + 1`), `A5Tests` (`2y + 1 ≤ z`, `2z ≤ 3y`) | still climbing | the same, and the rule that answers |
| `A5Tests` (inventory) | | two rows more, for the two trees; where the three rules are exact |
| The checker's description, in the tests that print it | | where the three rules are exact |

## 7. Proposals

| # | Proposal |
| --- | --- |
| P1 | Where a guard has too many ways, try the first 64 for a witness and count the case as left open. `64 ≤ a + b` and `100 ≤ a + b` would have their obvious answers again, and no refutation would rest on it. |
| P2 | In a case, weaken a guard by the bounds reached: with `a ≥ 1`, `c + a ≤ d` gives `c + 1 ≤ d`, which is a difference. The check would compute the edge itself. It settles the program of section 5. |
| P3 | Three unknowns pushed up are the most frequent reason. The number of ways grows with the square of what is lacking, so the limit of 64 is reached at 10. |
