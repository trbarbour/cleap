# Report M226: the numeric match a reader meets

2 January 2027 · brief: `doc/TASK-LEAN-AFTER-1702.md`, M226 (PR 1763) · base: main at `ab819a023` with step M225 (PR 1769) · trace: `doc/trace/M226.md`

**The two questions that the page `scripts/lu13/NEAREST.md` leaves open now have exact answers**: for 14 players one more seat is enough (5), and for 16 it takes four more (8). The query is the page's `games` with its `match` on a number. `#logic_neg_find` is unchanged. Only the body of the graph is new, and it is proved to have the source's results. Of 407 held-out requests 401 got an answer, and none was wrong. With the body as it was written, 15 of the first 200 got one.

No public command changes. The command that writes the graph, `#m226_graph`, is private.

## 1. Does the existing graph suffice?

**Yes for what is claimed, no for what is read.** `#logic_graph` accepts `games`, and its graph is right. What is missing is a reader for the `match`. So no new graph is needed: the commands could read the split query and speak of the graph that is there (`same_split`). Section 6 has that as a proposal.

## 2. The split

A number that is matched on gets two cases.

- In the case for 0 stands the guard `x = 0`, and each `match` on `x` is its first branch.
- In the other case stands **one** new unknown `p` with the guard `x = p + 1`, and each `match` on `x` is its second branch at this `p`.

A term without a name gets one first, such as the sum in `match add team (add team team) with`. The numbers are taken one after the other, so a `match` in a branch has cases only there. A case that ends in `failed` gets the guard `1 ≤ 0` instead, which the readers read.

What is proved:

- **`halves_iff`**: where the number has a total value, a total result is in one of the two cases exactly if the query has it. `halves_sound`: each case is sound for every value.
- **`split_iff`**: for total inputs the split query has the same total results, both directions. Changed inputs are total too.
- **`q.source`**, written for each query: for total public numbers a result is in the graph exactly where the source query has it.
- Only `propext` and `Quot.sound` are used.

**The premise is needed.** In `let x := succ failed` the name has a constructor and no number. A `match` on it takes the second branch and can have a result, but no `p` satisfies `x = p + 1`. `full` tells such names apart, and their `match` stays as it was written (`M226Tests.hollow`).

**A `match` needs less than a number.** Step M202 moves the guards of a name in front if the query needs its total value. A name that is only matched on stayed behind. `M226Front.lead` also moves where just the constructor is needed (`lead_iff`).

## 3. 14 and 16 players

| | By two teams | By three teams with a referee | Nearest |
| --- | ---: | ---: | ---: |
| 14 players | 7 seats | 5 seats, since 14 + 1 = 3·5 | **5** |
| 16 players | 8 seats | never, since 17 isn't a multiple of 3 | **8** |

Before, the command read only the first way, so it proposed 7 and 8 and left the smaller numbers open. Now it says "exactly 1 more is enough (5)" and "exactly 4 more is enough (8)".

The page also has `ruled`, where the `match` is written by hand as the guard `rest + 1 = 3·team`. Its answers were the same, but the page says that the two queries weren't proved equal. **`games_ruled` proves it**, for every number of seats and every result. The proof uses the `match` as it was written, not the split.

## 4. The cases of the brief (`Cleap/Tests/M226Tests.lean`)

| Asked for | What happens |
| --- | --- |
| **The same predecessor** | `twice` matches on `n` twice. It has 7 and never 4, which two different predecessors would give |
| An impossible predecessor | `never` has `n = 0` and a result only for a successor: "no result", by the guard `n = p + 1` |
| Nesting, and a `match` on an input | `nested` has three cases |
| A branch with an unknown of its own | `within`, and the second `match` on that unknown has cases only there |
| **A partly unread choice** | In `partly` the second way is a product. 3 is found in the first way. For 7 both cases of the first way are excluded, the second is open, and the whole stays undecided. For a change it says that 8 is enough and that the numbers before it are open |
| Changed inputs | `games`, `twice`, `nested`, `within`, `behind`, `partly` |
| More than eight cases | `many` stays as it was written |

## 5. Generated queries (`scripts/m226`)

The rules were written first. The truth is a loop over all values, which knows nothing of cases or graphs.

| | Queries | Requests | Answered by `#logic_neg_find` | Open | Answered by the table alone | Wrong |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Seed 13 | 40 | 200 | 200 | 0 | 12 | 0 |
| Seed 14 | 40 | 207 | 201 | 6 | 1 | 0 |
| Seed 13 with the public `#logic_graph` | 40 | 200 | 15 | 185 | 0 | 0 |

- The six open requests are about the one query with more than eight cases.
- Of 233 requests with a changed input 64 name a number, 167 say that no number helps, and two aren't read.
- **One reply of seed 14 disagreed with the truth at first, and the test program was wrong.** In `let z := free; atom!(z ≤ z) &> …` an inner `z` hides the outer one, so the guard bounds nothing, and no loop over its values is the truth. The generator now gives such a `z` the bound `x`. That changes one query of seed 14 and none of seed 13. Both seeds and the control were asked again, and the table has the second run.
- No times were taken. The search and the kernel's check are the command's, but a split query has more alternatives.

## 6. What I propose

`#logic_neg_find` could read a query so by itself, as it does with step M211's `each`: first as it was written, and with its cases only if that reads more. `same_split` is what its replies would need. Queries with a `match` on a number are natural, and a page for readers already has one. This changes a public command, so it is Tim's choice. The time it takes should be measured before it lands. **Tim chose "Add it" on 2 January: step M226A, `doc/reports/REPORT-M226A.md`.**

## 7. Limits

- At most eight alternatives. A case that its guards exclude counts too.
- The replies show the private numbers as `unknown 1`, since the split query has more alternatives than the definition. Which case an alternative is, is said by `#m226_graph`.
- Steps M225 and M226 each have their own command. A query that matches on a `Bool` and on a number would need both, one after the other.
- A `match` inside a recursion's step isn't split. Products aren't read, as before.
- Nothing is said here about the compiled query. For a `match` on a number the public `#logic_graph` and what follows it still do that.

## Reproduce

```sh
lake build Cleap.Tests.M226Tests
python3 scripts/m226/measure.py ask 13 40 DIR && python3 scripts/m226/measure.py judge DIR/13.jsonl
python3 scripts/m226/measure.py before 13 40 DIR2 && python3 scripts/m226/measure.py judge DIR2/13.jsonl
python3 scripts/m226/measure.py judge scripts/m226/data/*.xz
```
