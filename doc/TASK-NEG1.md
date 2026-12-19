# Task brief: step NEG1 (evidence for two polarities: the laws, in Lean)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/NEGATION.md` (D43; unit NEG1 of its sequence) and `doc/DESIGN.md` D12, D24, D39, D41, D43, L2, L4, L15, L17, L22

## Goal and scope

D43 commits the design to open-world constructive negation. A relation accepts a positive and a negative request. Each can produce answers; neither has to. At every shared, coherent, well-typed valuation the two kinds of evidence are disjoint, and both may be absent. Strong negation swaps the requests. `doc/NEGATION.md` gives the laws and six units of work, and says the first can proceed independently of the constrained-pair work.

This step is that first unit: **the laws as Lean definitions and theorems, with no search, no solver and no surface syntax.** It fixes the vocabulary the later units will use, and it tests the distinction that matters most: an undetermined goal is neither true nor refuted.

## What was checked before this brief

On Lean 4.25.0, in a scratch file that imports nothing, with evidence at one valuation as two propositions and a proof that they exclude each other:

```lean
structure Ev where pos : Prop; neg : Prop; disj : neg → pos → False

theorem not_not (p : Ev) : p.not.not = p := rfl
theorem not_and (p q : Ev) : (p.and q).not = p.not.or q.not := rfl
theorem not_or  (p q : Ev) : (p.or q).not  = p.not.and q.not := rfl
theorem undet_em     (h : p.Undet) : (p.or p.not).Undet
theorem undet_contra (h : p.Undet) : (p.and p.not).Undet
theorem contra_false (p : Ev) : ¬ (p.and p.not).pos
theorem Sound.and / Sound.or / Sound.not      -- `pos → G`, `neg → ¬ G` are preserved
theorem split_of_dec [Decidable G] (h : ¬ (G ∧ H)) : ¬ G ∨ ¬ H
```

All hold, the first nine with no axiom. So the clauses of `doc/NEGATION.md` are consistent as stated: disjointness is preserved by the three operations, negation is an involution and both dualities hold by definition, and an undetermined `P` leaves both `P ∨ ~P` and `P ∧ ~P` undetermined though Lean refutes the second's positive side. The two scope examples of the document were checked too: `¬ ∃ y, x = y + 1` is `x = 0`, while `∃ y, x ≠ y + 1` holds for every `x`.

That was one valuation and no typing. The step does it over valuations, with the project's own notions.

Parts, in stop order:

- **NEG1.1** Evidence pairs over a typing context, and the three operations.
- **NEG1.2** The laws.
- **NEG1.3** Soundness against a source proposition; the three questions as three statements.
- **NEG1.4** An open predicate: neither polarity; then a refutation.
- **NEG1.5** What an empty search does and doesn't show.

Six tasks run beside this one, and none shares a file with it: `doc/TASK-S9.md`, `doc/TASK-P8.md`, `doc/TASK-P9.md`, `doc/TASK-V8.md`, `doc/TASK-B7.md`, `doc/TASK-E4.md` (which classifies the module this step adds).

You may add one module under `KicsLean/` (the definitions and laws), one under `Cleap/Tests/` or beside the bridge's tests (the examples), and tests. Change nothing else. No attribute, command or syntax is added.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| W1 | What evidence is | For a typing context, two predicates on valuations, with a proof that no coherent, well-typed valuation of that context satisfies both (D39). They are propositions; this step says nothing of how either is searched. |
| W2 | The operations | Conjunction: both positive, or either negative. Disjunction: either positive, or both negative. Strong negation: the two swapped. The disjunction is logical. A shared nondeterministic choice has its own scope and identity and is not this operation. |
| W3 | Undetermined | Neither predicate holds at the valuation. No third value is introduced, here or at run time. |
| W4 | Laws | Disjointness preserved by each operation. Involution and both dualities, as equalities of evidence pairs. They say nothing of search order, cost or multiplicity, and no statement of this step mentions any of the three. |
| W5 | Soundness | Against a source proposition `G` at each valuation, stated independently of any search (L15): positive evidence implies `G`, negative evidence implies `¬ G`. Preserved by the operations, with `G ∧ H`, `G ∨ H` and `¬ G` as the source propositions. |
| W6 | The meaning of a strong negation | For a compound built with `~`, the positive column is its evidence meaning: the positive evidence of `~P` is the negative evidence of `P`. It is not "any proof of `¬ G`". The theorem that shows why: with that reading the swap fails, for an open predicate with a refutation that no rule produces. |
| W7 | Three statements, apart | Soundness (W5). Logical completeness, in two halves that are registered separately and only when proved: `G` implies positive evidence; `¬ G` implies negative evidence. Coverage by a search is a third and isn't stated here; only its place is named, so that no theorem of this step is read as one (D41). |
| W11 | Completeness under negation | Neither half transfers across `~` for free. Swapping the columns turns `P`'s negative completeness into `~P`'s positive completeness. `~P`'s negative completeness against `¬ G` needs stability of `G`, as an explicit hypothesis; no classical axiom supplies it (C1). |
| W8 | Exact and open | A defined predicate with an exact positive reading has `pos ↔ G`. An open predicate has sufficient rules in either direction and may have neither completeness half. Both are instances of one structure. |
| W9 | Growth | Adding rules to an open predicate keeps every earlier piece of evidence, positive and negative. Disjointness after the addition needs the assumptions to stay consistent, and that is a hypothesis, not a consequence. |
| W10 | Splitting | From a refutation of `G ∧ H`, negative evidence for the conjunction needs a decision of `G` at the valuation **and** the negative completeness of the operands. A certified joint refutation of the conjunction is kept available as a proof of `¬ (G ∧ H)`; it doesn't become negative evidence, and the strong dual isn't changed to admit it. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| L1 | The three operations are well defined: each result is disjoint at every coherent, well-typed valuation | Required for NEG1.1 |
| L2 | Involution; both dualities | Required for NEG1.2 |
| L3 | An undetermined `P` leaves `P ∨ ~P` and `P ∧ ~P` undetermined at that valuation; the positive side of `P ∧ ~P` holds at no valuation | Required for NEG1.2 |
| L4 | Soundness preserved by the three operations | Required for NEG1.3 |
| L5 | Exactness (`pos ↔ G`) is preserved by conjunction and disjunction. Under strong negation, exactness of `P` gives `(~P).neg ↔ G` and nothing more by itself. Against the source proposition `¬ G`: the positive completeness of `~P` is the negative completeness of `P`; the negative completeness of `~P` is `¬¬ G → P.pos`, which holds when `G` is stable at the valuation (decidable, for one) and is stated with that hypothesis. An instance with `pos := G` and no negative evidence shows the hypothesis is needed: there the claim is double-negation elimination for `G` | Required for NEG1.3 |
| L6 | W10: the split, with its two hypotheses; and an instance where the decision holds, the completeness half fails, and no negative evidence for the conjunction exists | Required for NEG1.3 |
| L7 | W6's counterexample | Required for NEG1.3 |
| L8 | An open predicate `bird` whose only positive rule gives Tweety and with no negative rule: for Fred, undetermined. Sound against two source propositions, one in which Fred is a bird and one in which he isn't | Required for NEG1.4 |
| L9 | With the rule "every bird has wings" and negative evidence that Fred has no wings: negative evidence for `bird Fred`, sound, with Tweety's positive evidence kept (W9) | Required for NEG1.4 |
| L10 | `Even` by its two constructors: exact, and negative evidence for `Even 3` by inversion | Required for NEG1.4 |
| L11 | Two evidence pairs, both empty at every valuation, sound for a true `G` and for a false one: so emptiness of both, even with every rule tried, establishes a gap and refutes nothing | Required for NEG1.5 |
| L12 | Emptiness refutes with two more hypotheses, and only with both: `G` implies positive evidence, and no positive evidence exists. Stated as a theorem with exactly those premises | Required for NEG1.5 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| C1 | Axioms of L1 to L7 | None beyond `propext` and `Quot.sound`; no classical axiom; pinned |
| C2 | The scope pair of `doc/NEGATION.md`: a local `y` under negation, and a free `y` hidden after one disequality | The first is `x = 0`; the second holds for every `x`; stated side by side |
| C3 | The coin: an outer choice constrained away from 0, and "no execution of a fresh local coin returns 0" | The first selects 1; the second is false |
| C4 | A search of the text of both modules for "fuel", "search", "probe" and "solver" in a statement | None: the step is about evidence |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit unaffected.
- [ ] NEG1.1: L1. NEG1.2: L2, L3. NEG1.3: L4 to L7, C1.
- [ ] NEG1.4: L8 to L10. NEG1.5: L11, L12, C2 to C4.
- [ ] One module of definitions and laws; no attribute, command or syntax.
- [ ] `doc/TRACE.md` gains section 87. `doc/reports/REPORT-NEG1.md` is added.

## Out of scope

- NEG2 to NEG6: residual structural disequality, certified arithmetic complements, generated duals, explicit rules as a surface feature, quantifiers and capsules in the search. They follow the constrained-pair work.
- Answers with conditions, bindings and constraints. This step's evidence is a predicate on valuations; an answer that denotes one is NEG2's first definition, and must use one joint model per answer (D41).
- Any representation at run time, a function from a polarity to a goal included. The report may say how that representation would denote an evidence pair.

## What to report back

In `doc/reports/REPORT-NEG1.md`: the status of each criterion and theorem; **design findings** against D43, `doc/NEGATION.md` and W1–W11, with evidence (this matters most). In particular: whether evidence is best indexed by a typing context, as W1 has it, or by something smaller; whether any law needed more than the document states; what L5 says about registering completeness for a negated goal; and what NEG2's answers would need from this step's definitions. Don't edit `doc/DESIGN.md` or `doc/NEGATION.md`; propose changes in the report.
