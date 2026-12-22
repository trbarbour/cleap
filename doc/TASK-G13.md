# Task brief: step G13 (claims already within reach: the closed rule's source, a field that fixes an unknown, a choice after `free`)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I11-V22-A7-P21-G12-M6.md` (section 4), and `doc/DESIGN.md` D34, D41

**Near the root:** nothing. `Cleap/Meta/PairGen.lean`, `Cleap/Bridge/GraphDecide.lean`, `GraphGen.lean` and the `G12*` modules. `doc/TASK-M7.md` needs part G13.3.

## Goal and scope

G12's table has 40 kinds of query, and 22 have all of pairing, graph, claims and point decision. For six more the parts exist and nothing joins them. This step joins them, and then gives a readable graph to a choice that follows only `free` bindings, which a maximum needs.

Parts, in stop order:

- **G13.1** The claims are assembled from the closed rule's source theorem.
- **G13.2** A point is decided where a field of the result fixes a private unknown.
- **G13.3** A choice in the body after `free` bindings has a readable graph.

You may edit the modules above, `PairEnvEmit.lean` if G13.1 must share its code, and new `Cleap/Bridge/G13*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read at `6b8d971`: `jointSource?` in `PairGen.lean` takes a `SourceLevel` theorem only when `#logic_pair_source` left a joint statement beside it; the older closed rule leaves none. The theorem that derives one, `SourceLevel.joint_of_noGuard`, exists and is used already on the other route. It asks that the program is the same term at every fuel and has no atom.

Counted from the table: G13.1 alone gives 24 of 40, G13.2 alone 24, both 28, as the review says. The four kinds of G13.1 are a pair without a guard: closed with a `free` binding; public with none, with a `free` one, with one that always fails. Those of G13.2 are a pair with a `free` private binding: closed and public, with and without a guard.

Run in Lean 4.25.0:

```lean
theorem exists_fixed {α : Sort u} {P : α → Prop} (u : α) (h : ∀ y, P y → y = u) : (∃ y, P y) ↔ P u :=
  ⟨fun ⟨y, hy⟩ => h y hy ▸ hy, fun h => ⟨_, h⟩⟩
```

It uses no axiom. It is all that G13.2 needs from logic; the rest is finding `u` and `h`.

Both parts were then tried on the table's closed `(y, y)`, with its generated `source`, `graph_iff` and nothing changed:

- `SourceLevel.joint_of_noGuard` gives its joint source theorem, with the program at fuel 0 as the term and one line for the absence of atoms (`propext`, `Quot.sound`).
- With `u` the first field and `h` from the equation of the pairs, membership of a point is decidable: `(1, 1)` is in the graph and `(1, 2)` isn't, both by `decide`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Y1 | The adapter | It starts from the registered source theorem of the query: its statement is rebuilt from the query and compared by definitional equality, then the joint statement is derived and used. Nothing is found by name. |
| Y2 | One registration | The joint form is derived evidence under the original registration, not a second `source`. Where a joint statement exists already, the two are equal by a test. |
| Y3 | Refusals apart | No source theorem; one whose statement isn't the query's; one that is right and has an atom or a program that depends on fuel. Three messages. |
| Y4 | A field that fixes an unknown | Where the graph says `∃ y, P y` and `P y` contains `result field = succ^k y` for a given total field, then `y` is that field less `k`, or there is none. The proposal is computed; the proof is `exists_fixed`, with the equation as `h`. **The rest of `P` is checked at that `y`**, guards and every other field included. |
| Y5 | Every read, one unknown | A second field that asks for another number excludes the point. The reply names the field, or the guard, that failed. A point that is included shows the unknown. |
| Y6 | Order | Fields first, then the shared choices, then a bounded unknown as today. A field may be fixed only under one alternative of a choice, and by different fields under different alternatives: eliminate after the split. |
| Y7 | What remains | An unknown that no field fixes and no choice bounds keeps today's refusal by name, also when others were eliminated. |
| Y8 | A choice after `free` | The body's alternatives are read below the numbers' quantifiers as they are below a shared choice (G12). The same description of bindings, one reader. The graph is a disjunction inside the quantifiers. (With one quantifier for each alternative it would be the same relation, since `∃` distributes over `∨`; the first form keeps one description of the bindings.) What must not be split is **the reads within an alternative**: guard and result speak of one `y`. |
| Y9 | Its pin | `G12Undef.freeOnly` changes from a refusal to a graph. Say in the report which of step E10's pins move, and why each did. |
| Y10 | Empty and unread | A relation proved empty is a result. A program not read is a refusal. They are never shown alike. |

## Theorems

| Id | Statement |
| --- | --- |
| H1 | The claims of the four kinds through the ordinary assembler; no new assembler. |
| H2 | `exists_fixed` for a total number read as `succ^k y`, with the case where the field is smaller than `k`. |
| H3 | The graph of a choice after one and two `free` bindings, both halves. |

## Tests

| Id | Test |
| --- | --- |
| T1 | G12's table with the same representatives: 28 of 40, and which moved. |
| T2 | Variants beside them: `(y, succ y)`, `(succ y, y)`, `(y, y)` at unequal fields, a field below its `k`, a third unknown that no field fixes, a field that always fails, a choice under which different fields fix the unknown. |
| T3 | Y1: a source theorem of another query with a similar name; one with the inputs exchanged; one whose program has an atom. Each is refused, with its own message. |
| T4 | Y4: a mutant that takes `y` from a field and doesn't check the guard admits a point that the graph excludes. |
| T5 | H3: a mutant that quantifies the guard's read and the result's read of one unknown apart, within an alternative, admits a value that the graph excludes: for `(atom!(y ≤ 1) &> y) <|> …`, a number above 1 that the other alternative doesn't give. |
| T6 | An alias chain through `z <|> z` for a `z` that always fails (the review's case): empty, and proved so. |
| T7 | `(atom!(b ≤ a) &> a) <|> (atom!(a ≤ b) &> b)` over two `free` numbers: its `graph_iff`, printed. |

## Acceptance criteria

1. T1's number, or the reason for each kind that is missing from it.
2. Axioms: `propext`, `Quot.sound`. No `sorry`; `partial def` in metaprogram code only.
3. T7's statement is in the report, for step M7.

## Out of scope

A representative for a finer division of the kinds. Coefficients other than one in a field. Value requests on the maximum (`doc/TASK-M7.md`).

## What to report back

`doc/reports/REPORT-G13.md`, and the entry `doc/trace/G13.md`: the table; what each of the twelve remaining kinds lacks, in one line each.
