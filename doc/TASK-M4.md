# Task brief: step M4 (acceptance test: a result that varies with the public environment)

21 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-E12-G9-P18-A4-R4-M3-I6-V19.md` (section 6, R4 and M3), and `doc/DESIGN.md` D41, Q26

**Near the root:** none expected. `Cleap/Meta/GraphGen.lean` (63 downstream) and the request commands may change. If the test needs a change to `Keys`, `Connect`, `Lift` or `Capability`, stop and report it: that is the finding.

## Goal and scope

M3 was met: `lo ≤ y ≤ hi` returning `y + 1`, with no generator changed. Its constant shift is the last case in which the result doesn't depend on the public input. The next test returns `y + lo`.

Parts, in stop order:

- **M4.1** Wording and evidence of replies (REPORT-M3 P1, P2).
- **M4.2** A result equal to a public variable (REPORT-R4 P1), and readable existence (P3).
- **M4.3** The client `y + lo`, through public commands.
- **M4.4** What a non-injective result would need: a note, with one failing example.

You may edit `Cleap/Meta/GraphGen.lean`, the request and reply modules of R4, new `Cleap/Bridge/M4Client.lean` and its tests. `doc/TASK-A5.md` owns the negative search and its library; `doc/TASK-G10.md` owns binders.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

In Lean 4.25.0, over `Nat`, with `G lo hi v := ∃ y, lo ≤ y ∧ y ≤ hi ∧ v = y + lo` (a scratch file, compiled without error):

- `G lo hi v ↔ lo ≤ v ∧ lo ≤ v - lo ∧ v - lo ≤ hi`, and `G lo hi v ↔ 2 * lo ≤ v ∧ v ≤ hi + lo`.
- `lo ≤ hi → G lo hi (2 * lo)`.
- `lo ≤ v - lo → lo ≤ v`. **So here the image condition follows from the lower guard.** For `y + 1` it didn't (`1 ≤ v` was needed when `lo = 0`). The first conjunct is still wanted: it is what makes `v - lo` the preimage, and it gives the reason "outside the image" its own evidence.
- At `lo = 2`, `hi = 4`: `¬ G 2 4 1`, `¬ G 2 4 2`, `G 2 4 4`, `G 2 4 6`, `¬ G 2 4 7`; no `y` has `1 = y + 2`; `2 = y + 2` forces `y = 0`, and `¬ 2 ≤ 0`.

These are facts about the relation. Whether the generator produces this graph for this source is what the step finds out.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| X1 | The witness's description | "The result at the lower endpoint of the private unknown's interval." Never "the lower endpoint of the result's interval" unless a monotonicity fact is in evidence. |
| X2 | A reply's content | Rendered from the evidence: the checked bound on the image, or the unique preimage with the first guard that fails at it, as an atom with its environment's values. The untruncated-subtraction lemma is checked before a reply shows `v - lo` as a preimage. |
| X3 | One preimage is enough only when it is the only one | The reply says which: "no preimage", "the one preimage fails guard g", or (not in this step) "every preimage fails". |
| X4 | Result equal to a public variable | A value is excluded by disagreement with that variable's total value in the request's environment. A term the reader can't read gives an unsupported reply, and never negative evidence. |
| X5 | Readable existence | A theorem from the selection law and the graph's equivalence, stated on the readable graph. The executable witness is exposed apart, with its provenance (generated from a law), as M3 has it. |
| X6 | The client | Public `lo`, `hi`; private `y`; `lo ≤ y`, `y ≤ hi`; result `y + lo`. Every theorem and reply through public commands. No generator is edited to make it pass; if one must be, the report says which rule was missing and why it is general. |
| X7 | The law | The offset law of U2 with a public term for `k`: its syntactic applicability (the offset doesn't mention the private binder) is one check, and its decision under a total environment another. |
| X8 | The image condition | Kept in the generated graph though it is implied here (see above). The report shows the equivalence with and without it. |
| X9 | Cuts | Visible beside the logical answer, also at budget zero, where the witness still comes from the law. |
| X10 | Non-injective results | Out of scope to build. M4.4 states, for the larger of `y` and `lo`, what a reason over a whole fibre would have to carry, and shows today's reply (unsupported, with a typed reason). |

## Theorems

| # | Statement |
| --- | --- |
| H1 | Generated: the graph equals the readable predicate `lo ≤ v ∧ lo ≤ v - lo ∧ v - lo ≤ hi`. |
| H2 | By hand, in the client: that predicate is equivalent to `2 * lo ≤ v ∧ v ≤ hi + lo`. |
| H3 | Generated: a result exists exactly when `lo ≤ hi`, with witness `2 * lo` (X5). |
| H4 | Coverage and correctness for the client, by the public assembler. |

## Tests

| Id | Test |
| --- | --- |
| T1 | At (2, 4): 1 excluded, outside the image; 2 excluded, preimage 0 fails the lower guard; 4 and 6 with witnesses; 7 excluded, preimage 5 fails the upper guard. The reason's kind is tested as data, never by its text. |
| T2 | `lo = 0`: the client coincides with M2's on every request in a box. |
| T3 | Singleton (3, 3); reversed (4, 2): absence, with its own evidence. |
| T4 | The binder's guards reordered in the source: same graph up to the generated equivalence, same replies. |
| T5 | Budget zero: witness and exclusions unchanged; cuts shown. |
| T6 | X4: a client returning `lo` under the same guards. |
| T7 | X10's example. |
| T8 | M2 and M3 clients: replies unchanged except for X1's wording, compared as data. |

## Acceptance criteria

1. No change under `Cleap/Meta/` outside `GraphGen.lean` and the request modules, or a report of why.
2. Axioms: `propext`, `Quot.sound`. No `sorry`.
3. Every refusal in the client's path has a semantic reason or is listed as a gap.

## Out of scope

Non-injective results. Multiplication by a public term. Two private unknowns in the result (`doc/TASK-G10.md`).

## What to report back

`doc/reports/REPORT-M4.md`, and the entry `doc/trace/M4.md`: whether a generator changed; what X7 needed; the next test's first obstacle.
