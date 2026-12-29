# Step M170A: `#logic_neg_find` with both steps, fixed before the run

The command gets step M170's reader for every requested value, and step M174's division of each row. The two were measured apart, each against the command without the other. Here they are measured together. `before` is the command of
main 63e52f28 (#1395), copied word for word (`Before.lean`).

## Replies

1. **Steps M170's and M174's requests** (743 and 134). Each text must be the one recorded there with the new part (`every`, `first`). Where another text is seen, a requested value also has rows that are divided now. Each of these is listed.
2. **Step M143A's 941 recorded requests**, before and now. No answer may be lost or turned round. Step M174 recorded three that are answered at last, four that the search answers in place of the table, and two with fewer guards. More may
   follow from the reader. All are listed.

## Times

`time`: the command before, now, and before once more to show the noise. One Lean process, nothing else running, three repeats, which is first changes. The requests are those that steps M170 and M174 timed. Medians, and heartbeats.

## Rules

- **Stop** and tell Tim first if an answer is wrong or lost, a name is wrong, or a request is more than 100 ms slower.
- What the search answered before may take 5% more time at most.
