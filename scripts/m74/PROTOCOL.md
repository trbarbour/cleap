# Protocol of step M74: public inputs that arrive as numbers, through a command

Brief: `doc/TASK-LEAN-AFTER-754.md`, M74. Written before any time was compared. Before that, `Check.lean` was run once at the sizes in it, and one unused input of 10^30.

## The question

Step M50 checks supplied private numbers in binary. A public input still reaches the check as nested successors. What does that cost in a whole command, from the request to the printed line,
and what is the least that has to change so that it costs nothing?

## Ways

`Compare.lean` says what each does: `old` (all in successors), `checker` (only the check is binary), `inputs` (the client's numbers go to the check), and for the whole reply `show`
(`#logic_neg_show`, which also searches). The first three prove one and the same statement about the generated query.

## Requests, for N = 3, 300, 3,000, 30,000 and 10^30

| Name | Query, public inputs | Private numbers | Must end with |
| --- | --- | --- | --- |
| `accept` | `between`, N and 2N | N | the result N |
| `swapped` | `between`, 2N and N | N | guard 1 |
| `unused large` | `unused`, 2 and N; no guard reads N | 3 | the result 3 |
| `last guard` | `last`, N | N, N + 2 | guard 3, the last |

`show` gets the first and the third as a request for that value. It isn't told the private numbers.

Each request and way is three times in one new process, and the median counts. The process has 9 GB of address space and 60 s, or 20 s at 10^30. What doesn't end is counted apart.

## What decides

- All ways that end must end alike.
- `inputs` is worth a change of the interface if it is at least ten times faster than `checker` at 30,000 in the kernel, and never more than 5 ms slower at 3 and 300.
- The proposal, if any, is the smallest change that gives this. It is for Tim; nothing changes here.
