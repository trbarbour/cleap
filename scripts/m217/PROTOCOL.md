# Step M217: the second reading at a lower price, fixed before the run

_Since step M217A the command itself has `quick`, and the private `#m217_find` is gone. To run the study again, take commit b75d92bb4. `measure.py tables scripts/m217/data` works in any version._

Base: main b89a8f2a8, with step M211A. The brief is `doc/TASK-LEAN-AFTER-1635.md`, M217. Of step M211's 125 requests that became more than 100 ms slower, eight say the same as before: seven plain requests of step M190's queries, and `outside value 1 1` with a line about a change.

## Seen before this was written

- **Where the time goes**, on the eight: reading takes about 1 ms once Lean has the terms, and a proof 90 to 190 ms in the kernel. A proof about `M211Each.each` takes twice what the same proof takes about `M202Front.front`.
- **Why**: `front` asks of every name whether the query needs it, and that goes through the whole alternative. For a plain unknown the answer changes nothing. `M217Quick.quick` looks at the name's value first. `quick_eq`: it gives the same query.
- One run of the eight with an earlier form of the test. `quick` took 54 to 87% of the time for the seven, and the same time for `outside value`. The test, evaluated by Lean's `whnf`, cost 35 ms where it didn't help and saved 48 where it did. So it is compiled code now.
- For all 53 queries below, what the compiled test says is what the proved `could` says. No reply about the nine new queries was looked at.

## Sides

| Side | The second reading |
| --- | --- |
| `slow` | as the command makes it |
| `quick` | with `M217Quick.each` |
| `tested` | the same, and only if an alternative that isn't read could be read then |
| `never` | none; only for the eight, to see what the second reading costs |
| `self` | `slow` once more; what differs is chance |

## Requests

1. Step M211's 1,377 requests and its 233 numbers asked again, each once in the first three ways.
2. Nine new queries, `fresh`: names in names, a choice in a name that depends on another name, a name whose value is a `match` and that one alternative uses, two alternatives that both stay unread, six alternatives. Requests by step M211's rule, and the numbers that the lines recommend. The truth comes from a loop for each name, without moving anything.
3. Step M198A's 2,089 lines and the 1,818 plain requests that step M202A recorded, with `#m217_find`.
4. Times: the eight with eight rounds and all sides. Step M211's sample of 176 and up to three of each new query, three rounds, four sides. One process, nothing else running. Each round starts with another side, and every second one goes backwards.

## Rules

- **Stop** if a reply of `quick` or `tested` differs from the one of `slow` by one letter. Then the test has skipped a useful attempt, or the query isn't the same.
- The old requests have the replies of the record, but for names where step M211 said `unknown N` (step M211A).
- No line and no reply about the new queries is wrong.
- Each request more than 100 ms slower than `slow` is named, in the medians and in the first round.
- **Success**: each of the seven takes at least 80 ms less, which is about what step M211 added, and `outside value` gains from the test. `quick` and `tested` are never slower than chance (`self`) explains.
- No command changes in this step.
