# Task brief: step M5 (acceptance test: a sum of two private numbers, excluded by a cover of its fibre)

21 December 2026 (second round) · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V20-M4-G10-A5-P19-E13-I7-I8-I9.md` (section 3, M4), and `doc/DESIGN.md` D41

**Near the root:** none expected. `Cleap/Bridge/GraphRead.lean`, `GraphGen.lean`, `ValRule.lean`, the witness law. If `Keys`, `Connect`, `Lift` or `Capability` must change, stop and report.

## Goal and scope

Until now a value had at most one preimage. With `a + b` and both private it has a line of them, and no single guard need fail on all of it.

Parts, in stop order:

- **M5.1** A readable graph for a number query with two private unknowns.
- **M5.2** The fibre of a sum: parameters and a map.
- **M5.3** Exclusion by a cover, through public commands.
- **M5.4** The positive side: a witness.
- **M5.5** Reasons in the source's own words; the endpoint theorem simplified.

You may edit the modules above, `NegTableGen.lean`, and new `Cleap/Bridge/M5*.lean`. `doc/TASK-G11.md` owns choices and empty telescopes.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run on `main` at `2be31e9`, for `sum2`: public `lo`, private `a`, `b`, `lo ≤ a`, `lo ≤ b`, returning `add a b`:

- `#logic_graph` states the graph over the source term, and **`graph_iff` isn't generated: "two private unknowns (out of scope: one at most)"**. REPORT-M4 section 5 expected the nested existential form here; the graph is the first obstacle, before the value reader.
- `#logic_graph_sound`, `#logic_graph_covers` and `#logic_neg_table` run. The witness law "does not apply to this body".
- With two crossing lower bounds, one private `y`, `exists_iff` is generated and reads `k ≤ max k l ∧ l ≤ max k l ∧ max k l ≤ h`. The first two conjuncts are always true. With no lower bound it reads `0 ≤ h`.

In Lean, over `Nat`:

- `v = a + b ↔ ∃ t, t ≤ v ∧ a = t ∧ b = v - t`; and `a ≤ v ∧ b ≤ v` doesn't imply it.
- `(∀ t ≤ v, ¬ l₁ ≤ t ∨ ¬ l₂ ≤ v - t) ↔ v < l₁ + l₂`: **two pieces, below `l₁` and above `v - l₂`, cover the fibre exactly when the value is excluded**, for any bounds and any `v`.
- `(∃ a b, l₁ ≤ a ∧ l₂ ≤ b ∧ v = a + b) ↔ l₁ + l₂ ≤ v`; with upper bounds as well (each interval non-empty), `↔ l₁ + l₂ ≤ v ∧ v ≤ u₁ + u₂`.
- 3 is excluded at bounds 2, 2; some `t` passes the first guard and some other the second; 4 has the witness `(2, 2)`.
- `v = max y k ↔ (v = k ∧ y ≤ k) ∨ (k < v ∧ y = v)`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| X1 | The fibre | Data: an interval of parameters whose ends are terms of the value and the public inputs, and a map from a parameter to the unknowns. For a sum, `t` from 0 to `v`, `(t, v - t)`. |
| X2 | Two obligations | For exclusion: every true preimage is represented. For a witness: the member proposed reconstructs a true preimage. They are separate theorems, and a representation that has only the first never yields a witness. |
| X3 | The cover | A finite list of pieces, each an interval of parameters with symbolic ends and the guard that fails throughout it. Checked arithmetically: the pieces cover the interval, each guard fails on its piece. Its size is independent of `v`. |
| X4 | Three replies | "Unreadable result", "no preimage at this value", "every preimage fails", the last with its pieces and guards. Tested as data. |
| X5 | The graph | `∃ a b, lo ≤ a ∧ lo ≤ b ∧ v = a + b`, generated. The arithmetic form `lo + lo ≤ v` is proved in the client, unless elimination gives it. |
| X6 | The witness | From a selection law for two unknowns, each at its lower endpoint, when no guard relates the two. Otherwise the law doesn't apply, and says so. |
| X7 | The recogniser of a sum | One small description of a recognised addition with what it depends on, shared by the four readers. Each reader keeps its own domain, and agreement is proved or tested on their intersection. No common reader that accepts only what all four can. |
| X8 | The reason's words | The atom keeps a reference to its operands in the source. The message shows the source's inequality with its values, and is used only where reconstructing it from the normal form is justified (natural subtraction). The normal form can still be shown. No matching by name. |
| X9 | The endpoint theorem | `exists_iff` drops a conjunct that follows from the endpoint being the largest lower bound: `k ≤ h ∧ l ≤ h` for the example above. It is stated on the selection record, with the membership proof; the executable endpoint stays apart. M4's axiom checks stay on. |
| X10 | Maximum | Not built: the recursive form stops at the source reading and the form by choice has no graph. The fibre type of X1 must be able to state its fibre. |

## Theorems

| # | Statement |
| --- | --- |
| H1 | Generated: X5. |
| H2 | Representation and reconstruction for a sum (X2). |
| H3 | A checked cover excludes the value; and for two lower bounds a cover exists exactly when the value is excluded. |
| H4 | The witness at the two lower endpoints. |

## Tests

| Id | Test |
| --- | --- |
| T1 | At `lo = 2`: 0, 1, 2 and 3 excluded by a cover; 4 and 5 with witnesses. For 3 the two pieces are `t` in {0, 1} (first guard) and {2, 3} (second). |
| T2 | A certificate with one point uncovered, one whose guard holds at a point of its piece, and one with a piece outside the interval: each refused. |
| T3 | `v = 10⁶` at `lo = 10⁶`: a certificate of two pieces. |
| T4 | `lo = 0`: nothing excluded. Upper bounds added: exclusion above. |
| T5 | M2 to M4's clients: outcomes unchanged; wording changed by X8 and X9 only. |
| T6 | Two crossing lower bounds, equal bounds, an upper bound below both, no lower bound. |

## Acceptance criteria

1. Every reply by public commands.
2. Axioms: `propext`, `Quot.sound`. No `sorry`; `partial def` in metaprogram code only.

## Out of scope

A maximum. Three unknowns. A guard relating the two unknowns. Coefficients other than one.

## What to report back

`doc/reports/REPORT-M5.md`, and the entry `doc/trace/M5.md`: whether X1 can state the fibre of a maximum; which reader was hardest to extend.
