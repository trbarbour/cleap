# CA2 — Give the Agda study an independent meaning

23 December 2026 · Task for Claude Code, approved by Tim · [Work streams](STREAMS.md) · [CA1](TASK-CA1.md) · [Review that sets the scope](REVIEW-CA0-CA1.md)

Tim approved CA2 on the safe cubical-compatible core, with sharing written as `bind`, following sections 2 and 3 of the review. This brief records that scope. Work stays under `agda/`. Unknowns and narrowing stay out. So does the generation of observers and name mappings, which is CA3.

| ID | Deliver | From |
| --- | --- | --- |
| W1 | Typed source expressions with choice, failure, `bind`, calls, pairs and structural recursion | Review 2; `STREAMS.md` CA2 |
| W2 | A demand judgement over bindings, independent of `Tree`, supplies, reflection and search. A demanded binding keeps its decisions across uses. An unused one contributes neither failure nor branching | Review 2; L5, L6, L15 |
| W3 | The six rows of CA1's contract on the source side, and three more: `bind x ⇐ failure inn 1`, `pair coin coin`, `bind x ⇐ (0 ⁇ 0) inn pair x x` | Review 2 |
| W4 | Sibling supplies never allocate the same identity. The premise that incoming choices are apart from the callee's supply is stated, and a collision is tested | Review 2; L24 |
| W5 | The height of a tree, counting all choice nodes, is enough fuel | Review 2; L19 |
| W6 | On exhaustion positions and derivations correspond one to one. A cut search reports no invented duplicate. A search that merges equal answers is refused | Review 3; L17, L18 |

Stop for review once these can be assessed on their own. That a generated program means what its source means is CA4.
