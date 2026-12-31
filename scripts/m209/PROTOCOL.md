# Step M209: repeated questions, fixed before the run

Base: main with steps M199A and M198A (PRs 1636 and 1643). `#logic_neg_find (changing := x)` may ask the same question about an alternative twice. `M209Memo` keeps the answers of one direction of one request, and looks a repeated question up.

## Seen before this was written

**The 242 repeated stops of step M198, found in its record** (`scripts/m198/data`): 239 of them are at the study's small limits. With the command's own limits 3 stops and 29 questions with nothing there were repeated, of 11,804. So few requests can gain anything. One request was asked, to see whether the program works: `twoStops` at 6, with two alternatives that both stop. There 5 of 18 questions are looked up, and the search takes 2.5 s in place of 4.3 s. `keys` was run too.

## Requests

Step M198's 1,124, about every input, in both directions, with its settings: small desks with `command`, `steps4`, `bits4` and `rounds1`, hard ones with `command`.

## Comparison

- **The same**: both searches run on the same rows, and everything that they report is compared as one text: every question with its end and the limits of both searches, the exclusions with their evidence, the plan and the causes. `one_same` proves it for one alternative. The way over all alternatives is a program and isn't proved, so this checks it.
- **Counts**: questions, and searches that were made. Their difference are the repeats that were looked up.
- **What a key needs** (`keys`, without Lean, from step M198's record): for alternative, direction, requested value, today's number, limits and range, pairs of questions that agree in all but that one part. Counted are the pairs, and those with another answer. Each of those would be a wrong answer from a memo without that part in its key.

## Times

One process, nothing else running, three rounds in turn: both searches, for the lines with a repeat at the command's limits, and for as many without one, the first ones of the same groups. Medians in ms, and heartbeats, which count allocations. A line that is more than 100 ms slower is named.

## Rules

- **Stop and tell Tim** if a report differs.
- No command changes in this step.

## Added after the three rounds

Four lines were more than 100 ms slower or faster in the medians, and single rounds differ by up to 4 s for the same work. So `again` asks these four eight times, the order changed each time. No rule changes.
