# Task brief: step B2 (two repairs to the capability record's diagnostics; the reading of an ordinary call)

17 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-107-116.md` §§4–5 and item 1 of its order, `doc/reports/REPORT-B1.md` (F4, F6), `doc/reports/REPORT-K2.md` §4 (H13), and `doc/DESIGN.md` D32, D34, D39, L15, L16, L20

## Goal and scope

Step B1 built the capability record. Astra found no false registered theorem in the shipped queries, and two places where the record's boundary says something the code doesn't back. Both were confirmed by reading `Cleap/Meta/Capability.lean` on `main` at `0328e05`.

1. **Contradictory advice.** `statementOf` refuses `sourceRaw` for a query whose reading is joint: the binding reading cuts at an atom, and a cut is not a failure. The three messages for a missing context and a missing typing proof end with "the raw claim is `sourceRaw`", whatever the reading. For a joint query that advice can't be followed.
2. **Unknown read as binding.** `readingText` prints "none recorded" for a query with no entry. The statement builder matches on the same lookup and treats a missing entry as binding. The lifter does the opposite for a callee with no entry, and counts it as joint.

The third part is the next reader extension. `source%` reads a declaration with parameters open, and `sumTo` has an open pairing (`Cleap/Bridge/SumToOpen.lean`). A call of a non-recursive declaration is still outside the fragment.

Parts, in stop order:

- **B2.1** The fallback advice follows the reading.
- **B2.2** A missing reading is not binding.
- **B2.3** The migration list.
- **B2.4** The reading of a call to a non-recursive declaration.

Two tasks run beside this one:

- step P1 (in progress, PR 117 open) edits `Cleap/Meta/Connect.lean`, `Typing.lean`, `Cleap/Bridge/Capability.lean`, `CapabilityRecordTests.lean` and the typing tests. Put this step's record tests in a new file;
- `doc/TASK-U1.md` edits the round and search modules under `KicsLean/`.

You may edit `Cleap/Meta/Capability.lean`, `Cleap/Bridge/Extract.lean`, `ExtractTests.lean`, `scripts/check-classical.sh`, add modules under `Cleap/Bridge/`, and add tests. Don't change the fixed statements of `source`, `sourceRaw` or `SourceLevelA`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| M1 | Advice for a joint query | Name the missing evidence (no generated context, with the lifter's reason; or no typing proof, with `#logic_typing`'s reason) and say that the binding reading cuts at atoms, so there is no raw fallback. Recommend `sourceRaw` only when the reading is binding. |
| M2 | What the reading says | It is a conservative classification of the generated group. A message may say the query "may post an atom through `c`"; it must not say that `c` posts one when `c` only lacks a record or the atom can't be reached. |
| M3 | A missing reading | A claim stated as the query's own reading (`source`, and `sourceRaw` as its binding form) requires a recorded reading, or a proof in the code path that the missing case can't reach there. `paired`, whose statement is read off the theorem, stays available and is labelled as a supplied specification. |
| M4 | A call | `f a₁ … aₙ`, for a non-recursive `@[logic]` declaration `f` that the reader can read open, is read as `let x₁ := a₁; …; let xₙ := aₙ; body`, each argument bound once, in the order of the context. The open theorem of `f` is used under those bindings. |
| M5 | What stays out | A recursive declaration is still read only at its calls, as `recNat`. A callee the reader can't read open, a partial application, and a higher-order argument are refused, each with a pinned message. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| D1 | The reader's term of a call equals the `let`-chain of M4 over the callee's open term, by `rfl`, for a one-argument and a two-argument callee | Required for B2.4 |
| D2 | A pairing of a two-argument call from the callee's open pairing by `Snd.let_` and `CmpF.let_`, with distinguishable arguments (say `f a b := a + 2 * b` at two different choices) | Required for B2.4 |
| D3 | A call that uses one choice twice, `g (x ? y)` with `g a := a + a`: the observations are the doubled values only | Required for B2.4 |
| D4 | Two mutants fail, independently: the reader with the two binders reversed, and the reader that duplicates an argument where it is used twice | Required for B2.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| J1 | A joint query with typing made unavailable (`set_option` that disables generation, or a shape `cleap_typed` can't type) | The message names the missing typing evidence and says there is no raw fallback. It doesn't mention `sourceRaw` as a route |
| J2 | A joint query for which the lifter declines a context | The same, with the lifter's reason |
| J3 | A binding query in each of the two situations | The message still recommends `sourceRaw` |
| J4 | A joint query whose atom sits in a callee without a record | The message says "may post", and names the callee as unrecorded |
| J5 | A program with the right shape and no recorded reading (built by hand, outside the lifter) | `source` and `sourceRaw` refused, with a message that names the missing record; `paired` accepted, labelled as supplied. Pin first what happens today |
| J6 | `scripts/check-classical.sh` | `Cleap/Bridge/SumToOpen.lean` is on the migration list, with the other migrated bridge proofs |
| J7 | `source% sumToCall` | Read, and equal to the term of `sumChoice` that the open pairing already uses |
| J8 | A partial application, a higher-order argument, and a callee the reader refuses | Refused, with pinned messages |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] B2.1: J1–J4. B2.2: J5. B2.3: J6. B2.4: D1–D4, J7, J8.
- [ ] No registered capability changes status. `REPORT-B1.md` F4 is amended: the fallback is for binding queries.
- [ ] `doc/TRACE.md` gains section 51. `doc/reports/REPORT-B2.md` is added.

## Out of scope

- Typing of atom programs by `cleap_typed` (REPORT-B1 F8). It edits the typing modules, which step P1 holds; do it after P1, or hand it to that thread.
- A pair-valued pairing (P1.4).
- Calls of recursive declarations beyond `recNat`, and mutual recursion (Q25).
- A hand-supplied context (closed in D32).

## What to report back

In `doc/reports/REPORT-B2.md`: the status of each criterion and theorem; **design findings** against D32, D34 and M1–M5, with evidence (this matters most). In particular: whether the missing-reading case is reachable for a lifted query; whether the reading should carry "unknown" as a third value; what the call reading needs for a callee with atoms (the open soundness rule asks for an argument with no atom); and whether binding arguments by `let` loses anything a demand-sensitive callee would observe. Don't edit `doc/DESIGN.md`; propose changes in the report.
