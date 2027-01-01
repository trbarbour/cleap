# Step M211: a changed input after the second reading, fixed before the run

Base: main 760a398e6, with steps M198A and M199A. `#logic_neg_find` reads a query a second time with the unknowns, guards and choices of its names in front (step M202A), and `(changing := x)` doesn't. `#m211_find` does, in two ways that differ from the command: each alternative is read by itself (`M211Each.each`), and the line about the input is also said where the table answered.

## Seen before this was written

`Cleap/Tests/M211Tests.lean`: 38 requests of eight queries, with their replies. Of the queries below, `both`, `one`, `drop`, `never` and the two with `SOMETIMES` are of the same kinds, with other guards. No request below was tried and no time was looked at. From step M202's record the plain replies of its 187 requests are known.

## Requests

`measure.py` writes them. The truth is worked out in Python from the text of the query, with a loop for each name and without moving anything, for the inputs 0 to 25.

1. **A changed input.** 44 queries: step M202's 34 and ten new ones. `after` (7) has a name that is used after a choice. `unread` (3) has a guard that may not be moved, and a name that only a `match` asks for, beside another alternative and alone. Each query is asked for any result and for up to four numbers: the smallest, the middle and the largest result at the inputs 0 to 12, and one that is never a result. All inputs from 0 to 8 without what is asked for.
2. **Direct re-entry.** Every number that a line calls enough is asked about without `(changing := …)`, and for an exact one also its nearer neighbour.
3. **The plain reply**: step M202's 187 requests, those of the ten new queries, and all of 2, as both commands answer them.
4. **Older requests.** Step M198A's 2,089 lines, with `#m211_find` in place of the command. Steps M170's, M174's and M143A's 1,818 plain requests, as both commands answer them.
5. **Times**: up to three changes and one plain request of each query, by lot. One process, nothing else running, four rounds, and which command is first changes. Medians.

## Rules

- **Stop** if a line or a plain reply is wrong: a number that has nothing, a nearest number that isn't the nearest, a number excluded that has a result, or an alternative that hasn't it.
- A complete line of the command has to stay, letter for letter. So has a plain answer.
- A line that is complete, one that is open with a number that is enough, and one that says nothing are counted apart.
- For one value the nearest number is never nearer than for any result.
- Each request more than 100 ms slower (median) is named.
- No command changes in this step. What a public command should do is a question for Tim.
