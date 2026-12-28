# Step M163A: `#logic_neg_find` with and without named sums, fixed before the run

Tim chose "Teach the command" on 28 December 2026. Step M163 has the study of the reader. Here the command itself is compared, on the main branch that it lands on.

## 1. What changes: every recorded request

`sweep` asks step M143A's 941 requests again and compares each reply with the one recorded there for the command (`scripts/m143a/runs.jsonl.xz`, side `now`).

- A reply may change only where the old one says that the query isn't a plain list of guards, and there only to an answer of the search, or to a different reason to ask the table.
- No answer is lost, and none is turned into its opposite.
- A reply that changed because of another step that landed since, such as the limit of step M155, is listed with that step.

## 2. What it costs: step M163's 93 requests

`time`: the command, and the command without the new reading (`#m163a_before`), and that once more to show the noise. One Lean process, nothing else running, five repeats, the first way in turn. Medians, and heartbeats.

- The reply has step M163's recorded text, except where step M155's limit changes the evidence. Then the names are checked again as there, from the text alone.
- Each request more than 100 ms slower is named. Tim knows of nine, 0.15 to 0.25 s each: `boxes` (0, 1), (5, 1), (5, 2), (5, 7), (50, 3), `crates` (5, 1), (9, 4), `trays` (5, 1), (12, 7).
- **Stop** and tell Tim first if a name is wrong, an answer is lost, or a request outside these nine is more than 100 ms slower.
