# Task brief: step I8 (a trial: two independent changes as one tested candidate)

21 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-E12-G9-P18-A4-R4-M3-I6-V19.md` (section 1, items 3 and 4), `doc/integration/PLAN.md` (P6), `CLAUDE.md`

**Near the root:** nothing; scripts and documentation only.

## Goal and scope

**Parked by Tim on 21 December, after the dry-run script landed: no neighbouring pair of 63 was eligible (`doc/integration/PLAN.md` section 7). No candidate lands. What follows is the brief as it was.**

Tim adopted this trial on 21 December. **Start this step when step I7 has merged**: its stage timing is the baseline. The trial changes the rule of `CLAUDE.md` that one change lands at a time, so part I8.1 comes first, and **no candidate lands until Tim has amended `CLAUDE.md`**; a dry run (T2) needs no amendment.

A serial queue serves one change per service time. The trial tests `main` with two reviewed changes merged, once, and lands both.

Parts, in stop order:

- **I8.1** The rule's text, proposed for `CLAUDE.md`.
- **I8.2** The candidate, by script.
- **I8.3** Split on failure.
- **I8.4** Five candidates, compared.
- **I8.5** GitHub's merge queue: what it would take.

You may edit `scripts/integrate.py`, `doc/integration/`, and propose text for `CLAUDE.md` and `doc/CHECKS.md` in the report (Tim edits `CLAUDE.md`).

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| B1 | Eligible | At most two changes, both reviewed, both ready at the same time. A ready change is never held back to fill a candidate. |
| B2 | Excluded | Workflow, audit, toolchain and near-root changes; changes whose files overlap; a change that depends on the other. Decided from the diff and the import graph (step I9's script), never from the description. |
| B3 | The candidate | A branch from the recorded `main` with each exact head merged in order, by two merge commits. All gates run on its tip. The combined diff is read by the integrator before the run. |
| B4 | Landing | The three revisions (`main`, both heads) and the candidate's tip are rechecked; then `main` is moved to the tip in one push, so both land or neither. The two pull requests are closed as merged only after `main` shows their heads as ancestors. |
| B5 | The intermediate tree | `main` + the first change is in history and was never tested. The log says so for each candidate. The tip is what was tested, and it is what `main` rests on. |
| B6 | Attribution | Both reviews are linked from the candidate's log entry; the merge commits keep each change's title and number. |
| B7 | Failure | A red candidate is discarded. Each change is tested alone against the current `main`, in the usual way. No bisection beyond two. |
| B8 | Red `main` | Stops everything, as now. |
| B9 | Comparison | Against matched serial landings from step I7's timing: time to the first and to the second delivery, runner minutes, retests included. Hypothetical savings aren't counted. |
| B10 | Stop rule | The trial ends after five candidates, or at the first check missed or the first tail wait worse than serial. It continues only on Tim's word. |
| B11 | The merge queue | Tim's intent is to move to it if the trial pays. A description, with no change made: what the workflow needs (`merge_group`, store keys for its refs, the required job), what moving the repository to an organization involves (redirects, the apps' permissions, Codex and Claude integrations), and how its candidates differ from B3. |

## Theorems

None.

## Tests

| Id | Test |
| --- | --- |
| T1 | The eligibility check on the landings of 20 December: which pairs it would have admitted, and that 271 and 273 (a workflow change, a near-root fix) are refused. |
| T2 | A dry run: a candidate built and tested, not landed. |
| T3 | A candidate made red on purpose in a scratch pair: discarded, both retested alone (B7). |
| T4 | A head that moves during the candidate's run: nothing lands. |

## Acceptance criteria

1. `main` never rests on an untested tree.
2. B9's table for every candidate.
3. No rule in `CLAUDE.md` is edited by this step.

## Out of scope

Candidates of three or more. Enabling the merge queue. Batching anything B2 excludes.

## What to report back

`doc/reports/REPORT-I8.md`, and the entry `doc/trace/I8.md`: B9's comparison; what B2 refused and whether it was right to; a recommendation on B11.
