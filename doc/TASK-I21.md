# Task brief: step I21 (what the upgrade left: readers, a tag, an option, a second kernel)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-LEAN-THROUGH-373.md` (sections 3 and 5), `doc/reports/REPORT-I17.md` (section 8) and `doc/reports/REPORT-I19.md` (section 5)

**Near the root:** none. `scripts/`, `.github/workflows/audit-full.yml`, `Cleap/Meta/Body.lean` only for I21.1, tests, and `doc/CHECKS.md` for the text of I21.2. L13, D29 and the required checks stay as they are.

## Goal and scope

Moving to 4.36.0 showed that a reader can lose a body without a word. The review answers the five proposals of that step, and this step carries the answers out.

Parts, in stop order, each worth landing alone:

- **I21.1** One way to read a definition, and a check of the source text for others.
- **I21.2** The exception for Lean's tag readers, written down beside the validator's rule.
- **I21.3** A probe that is run at each upgrade: `backward.match.sparseCases`.
- **I21.4** A second kernel over the export, once a week, outside the required checks.
- **I21.5** A trial: the comparison of the memos back in the build job.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run on 4.36.0:

| | |
| --- | --- |
| `.value?` in our Lean files | 52 lines, those of the readers themselves among them |
| `leanexport Cleap` | 50 s, 835 MB |
| `con-ron --verified` on it, four cores | accepts 181,714 declarations in 3 min 6 s |
| The same for `KicsLean` | 24 s and 1 min; 68,296 declarations |
| `leanchecker` on one module | about 1 s for three modules, 7 s for `Cleap.Bridge.GraphGen` |

**Not run:** any of these on the test libraries, or in CI.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| R1 | The rule for readers | `bodyUses`, `usesOf` and `valueOrProof?`. A line elsewhere that uses `.value?` is listed in a file with its reason, or moved. The text check catches accidents and proves nothing |
| R2 | A body that isn't there | A reader gives different answers for “no body is available” and “a body that uses nothing”. Tested with an opaque constant, an absent one, an extension that wasn't loaded, and an auxiliary inside an auxiliary |
| R3 | The tag readers | The exact shape, the owner and the position of the constructor are checked, as now, with the six forgeries. The text says that it is recognition of what this toolchain makes, that a name's ending or an unsafe neighbour gives no permission, and that another toolchain needs a new look |
| R4 | The option | The probe switches it for one representative `match`, compares the paths to axioms and not messages, and keeps a small structural alternative beside it. It says what to repair before a port if the option is gone |
| R5 | The second kernel | In the weekly workflow, on a clean export, with the required roots named: an empty export is accepted by every checker. Record which declarations it covers and which not. `leanchecker` shares Lean's kernel, and `con-ron` is another program: the report says which kind of independence each gives |
| R6 | The trial | Three matched pairs of runs: cold, an edit near the root, an edit of a test. It is adopted only if the last required check isn't later by more than a minute, and the stand-in is deleted only when the same injected faults fail in both layouts |

## Tests

| Id | Test |
| --- | --- |
| T1 | A new `.value?` in a scratch file is refused, with the file to list it in |
| T2 | The four cases of R2, each with its own answer |
| T3 | The weekly job fails for a missing root, for a declaration altered in the export, and for an empty export |
| T4 | CM1 and the self-tests of the checks are unchanged |

## Acceptance criteria

1. No verdict of the audit changes.
2. The required checks take no longer.

## Out of scope

Dividing the audit (I19's P1), though a profile of its last 74 to 81 seconds is welcome in the report; any change of L13 or D29; a required check by a second kernel.

## What to report back

`doc/reports/REPORT-I21.md`, `doc/trace/I21.md`.
