# Step CA36J: any number of stops through the shared driver (30 December)

Source: `doc/TASK-AGDA-CA36.md` (PR 1571), CA36J. Report `doc/reports/REPORT-CA36J.md`. Base `001d878051e87f7514eb0b44309bd2989dde4260`. New files only, under `agda/clients/CA36J/`, `agda/test/refused/CA36J/` and `agda/ca36j/`, and the step's own `agda/caf3/inventory/CA36J.tsv`. `Saved`, CA35I, the guide, the pins, `check.sh` and CI are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA35I's theorem for a finite sequence of successful reopenings | `Stops.Kept`, `as-one` | Part 1 of `run.py` |
| The last number exposed at each stop | The premise `last-number 0 os ≤ sum ws` of `and-again`, over all lines so far | `OwnNumber` refused |
| Concatenation and order | `as-one`: equality of lists | Part 1, with an account of the order |
| Status | `as-one` | Part 1 |
| Compatibility with another page | `next-alike`; a further `and-again` | `Controls.after-the-end`; part 1 |
| A cut | Any quota | `first-stop`; 628 cases in part 1 |
| A stop without progress | `rs′` may be empty, and pages may be empty | `no-page`, `empty-page`; part 1 |
| One fewer call than required | `Failing.too-few` | `one-short`; `OneCallShort` refused; part 1 |
| A malformed text | `Failing.not-taken` | `malformed-text`; part 1 |
| Separate processes, the landed bundle | CA35I's `program`, as it is | Parts 1 to 3 |
| An independent reference | `text_of` and `in_order` in `run.py` | Part 1 |
| No assumption about a changed renderer | Statements about rows as data | Section 5 of the report |

## Audit of the roots

`Stops`, `Failing` and `Right` are verified core. `Controls` is executable support, since `Saved.Driver` reaches `Agda.Builtin.Strict`. All have the options `--safe --cubical-compatible`. `ca36j/Main.agda` is a driver with one postulate, for input and output. The files under `test/refused/CA36J/` must fail, and no root imports them. `Controls` has the closed computations, and only a refused file imports it.

## Decisions, and what was rejected

**A history is a type with the user's own premises.** Each premise is about lines and texts that a user sees. A list of stops with a side condition was rejected: the condition for stop n depends on the lines of all processes before it, which a list doesn't have.

**The last number is taken over all lines so far.** A process without a page shows no number, so its own lines aren't enough.

**The proof compares each process with the first one, had it gone on.** `Saved.RepliesRight.resumed` gives this for one stop, so nothing is said about the search itself again. Applying CA35I's `in-two` repeatedly doesn't work, because its first process has to begin the search.

**`its-text` names the text by its number.** Then two ways to stop, and both stores, give one text at once.

**Too few calls are a theorem of their own.** `Kept` has no case for a failure, because a failure leaves nothing to keep.

## Left open

That a user goes on from the last text can't be checked by a process. The report recommends a line in the guide.
