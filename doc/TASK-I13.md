# Task brief: step I13 (integration: the last look before a merge, and why a change overtakes)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I12-V23-P22-G13-M7-A8.md` (section 4), and `doc/DESIGN.md` D29

**Near the root:** nothing. Scripts and documentation. It may land at any time, and first is best, since every later landing uses it.

## Goal and scope

Step I12's queue now waits through a GitHub outage. That made one of its own guarantees weaker: the look at `main` just before a merge can be five minutes old. And when a change overtakes an older one, the record says that it did and not what the older one lost.

Parts, in stop order:

- **I13.1** The last look, protected across retries.
- **I13.2** What an overtake costs, recorded when it is chosen.
- **I13.3** The race measured from start to verdict.
- **I13.4** A log that shows every landing.

You may edit `scripts/`, `doc/CHECKS.md`, `doc/integration/`. Workflows only if I13.3 needs a clock there.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read at `822cc30`: `observe` in `scripts/integrate.py` reads the pull request and `main` first, then the reviews, threads and runs. Each of those reads goes through `read_again` in `scripts/main_checks.py`, which can pause for 315 seconds in all. The merge request pins the head, so a changed head is refused by GitHub. A changed `main` isn't: it is found from the merge's first parent, after landing.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Q1 | When the last look is good | When no read in it had to pause, and `main` and the head, read once more as the last thing before the write, are the recorded ones. Otherwise the look is thrown away and made again. |
| Q2 | How the code says so | A look that had to pause has another type, or a field that the merge function's argument can't be built from. Not a comment and not a Boolean that a caller may forget. |
| Q3 | A write whose answer is lost | Never repeated blindly. First the pull request is read: merged with the recorded parents, merged with others (stop, report), or not merged (start again at the look). |
| Q4 | What isn't claimed | GitHub has no merge that is conditional on `main`. One writer stays the rule; this makes the interval short, not zero. |
| Q5 | An overtake | At selection the record holds: the oldest change's remaining allowance to 45 minutes; the predicted time until it would land if it goes second, its own refresh included; the estimated rebuild sets in both orders; and the reason. |
| Q6 | The rule | The oldest ready change goes first when an overtake would use up its allowance, unless the other is a prerequisite. An exception carries its reason. |
| Q7 | The replay | 324 before 323, with 322 waiting: both orders, from the recorded times and `rebuild-sets.py`. It says what the estimate is, and doesn't call the other order's time a measurement. |
| Q8 | The race | One monotonic clock from the start of the ordinary build to the verdict, around everything: deleting outputs and changing the store too. Compared with ordinary builds of like inputs and like caches. |
| Q9 | The log | Every landing appears, conflicts and lone landings included, beside the series that is comparable with earlier rounds. Opening to landing is added. The ten pairs are counted on, with trials by hand and replays shown apart. |

## Tests

| Id | Test |
| --- | --- |
| T1 | `main` moves while a later read of the same look is pausing: no merge request is sent. The same for the head. |
| T2 | A read pauses and nothing moved: the look is made again, and then lands. |
| T3 | The answer to the write is lost, in the three cases of Q3. |
| T4 | An overtake that would use up the allowance is refused without a reason, and recorded with one. |
| T5 | A mutant that skips the second reading fails T1. |

## Acceptance criteria

1. T1 to T5 in the self-tests of the checks.
2. The replay of Q7 in `doc/integration/merge-log.md`.
3. No gate is weaker than before, and no verdict is reused that wasn't.

## Out of scope

Two early builds at once. Merging by GitHub's own queue. Reusing a verdict.

## What to report back

`doc/reports/REPORT-I13.md`, `doc/trace/I13.md`: how often a look was thrown away, and how long recovery took.
