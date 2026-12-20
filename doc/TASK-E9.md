# Task brief: step E9 (the new elaborators: registration, rollback, and what a client sees)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-G3-NEG4-G4-V14-V15-P14-E8.md` (its section on E8), `doc/reports/REPORT-E8.md` (section 5), `doc/reports/REPORT-G3.md` (F4), and `doc/DESIGN.md` D29, D42

## Goal and scope

Step E8 gave every generator one rollback wrapper (`Cleap/Meta/Atomic.lean`) and tested the generators that existed. Step G4 then added three pair elaborators, and `#logic_pair_source` was never in the registration audit. Registration and rollback are different tests, and each elaborator owes both.

Parts, in stop order:

- **E9.1** `#logic_pair_source` in the registration audit.
- **E9.2** Injected failures for the three pair elaborators.
- **E9.3** What an importing client sees.
- **E9.4** Injection options are test-only.
- **E9.5** `statementDiff`'s diagnostics.
- **E9.6** Generated terms and auxiliary declarations.

You may edit `Cleap/Bridge/E5Registration.lean`, `Cleap/Bridge/E8Rollback.lean`, `Cleap/Bridge/E8Tests.lean`, `scripts/test-checks.sh`, `doc/CHECKS.md`, the diagnostics in `Cleap/Meta/`, and fixtures. Other briefs change what the graph and negative commands emit (`doc/TASK-G5.md`, `doc/TASK-G6.md`, `doc/TASK-R1.md`, `doc/TASK-U1.md`); each of those adds its own tests under the pattern this step fixes. Merge `main` before review.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| W1 | Two tests per elaborator | *Registration*: everything it emits is recorded (step E5's check). *Rollback*: after an injected failure nothing remains, and a retry under the same names succeeds (step E8's five absences). G4's pair fixtures stay as they are; these are added. |
| W2 | Where to inject | After the first declaration, and after a bundle has been registered (`q.env`, `q.graph` of the pair route), since a bundle writes an extension a plain theorem doesn't. |
| W3 | The client's view | A module that imports a generating module checks the exact set of claims and the provider it sees, by name, not by count. A fixture in which the count is equal and one claim's contents differ must fail. |
| W4 | Dependent claims | A graph request whose prerequisite was rolled back lists no capability. A successful sibling and a failed dependent claim in one request: the sibling is committed, the dependent isn't, and `#logic_claims` shows exactly that. |
| W5 | Options | The `cleap.test.*` injection options and V14's cancellation mutant option may be declared and read in library modules and set only in fixture modules. A text check in `scripts/test-checks.sh` enforces it. The check guards against accident; `doc/CHECKS.md` says that it is no proof about clients, and that a mutant still passes through ordinary proof checking. |
| W6 | Diagnostics | `statementDiff` distinguishes different heads from different argument counts and says which. When role recovery fails, both whole statements are shown. Instance arguments are still recovered from the theorem's type; nothing is duplicated into metadata. |
| W7 | Auxiliaries | A generated term doesn't use pattern-matching syntax that makes Lean create an auxiliary declaration (`let ⟨..⟩ := ..`, `match`), or the generator records the auxiliary. A check over the generators' emitted terms, or over the environment after each fixture, finds an unrecorded one (step E5's check already does the second; say which generators it now covers). |

## Theorems

None.

## Tests

| Id | Test |
| --- | --- |
| T1 | `#logic_pair_source` with one emitted declaration left unrecorded (a fixture): the registration check fails; then the fix. |
| T2 | For each of the three pair elaborators: W2's two injection points, the five absences, a retry. |
| T3 | W3's equal-count fixture. |
| T4 | W4's request with a sibling and a dependent. |
| T5 | A library module that sets an injection option (a fixture copy outside the allowed list): the text check fails. |
| T6 | Two statements with different heads, and two with different argument counts: two different messages (W6). |
| T7 | Time and memory of `lake test` and the audit, before and after. |

## Acceptance criteria

1. Every command in `Cleap/Meta/` and `Cleap/Bridge/*Gen*.lean` that emits a declaration is listed in the report with its two tests.
2. The exception list stays empty; pins move only by counts.
3. A docs-only change still skips CI.

## Out of scope

Changing what any generator emits on success. A certificate language for the audit's record.

## What to report back

`doc/reports/REPORT-E9.md`: the list of criterion 1; anything an elaborator had left behind; whether W3 found a difference that counts had hidden. `doc/TRACE.md` section 127 is reserved.
