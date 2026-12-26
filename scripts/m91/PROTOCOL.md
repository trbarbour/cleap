# Protocol of step M91: where a request reads its public inputs

Brief: `doc/TASK-LEAN-AFTER-811.md`, M91. Tree: main 5205527c, with steps M50A (PR 824) and M74 (PR 857). Written before the comparison was run. Before that I had run each site and way once at `LO` = 300, and the wrong reading and `boundary` at larger numbers.

## The questions

1. Which parts of `#logic_neg_show` count the successors of a public input, and what does each cost?
2. For a found point: what is gained if the search, the check, or both get the inputs as numbers?
3. What happens to a wrong reading, and to inputs that aren't written as numbers?

## The request

`sum` (`Requests.lean`): `LO ≤ a ≤ b`, the result `a + b`, and an input `Z` that no guard reads. The command finds the private numbers itself, `a = b = LO`.

| Case | `LO` | `Z` |
| --- | --- | --- |
| small | 2 | 3 |
| large, not read | 2 | N |
| large, read | N | 3 |

N = 300, 3,000, 30,000 and 10^30.

## Sites, evaluated by the kernel one at a time

`count` (only `(Val.ofNat LO).num?`), `total` (is the input total?), `rules` (the table's rules at the value), `exactness` (may they say that no rule applies?), `search` (step M7's least numbers), `replay` (the check, step M50A),
`member` (search and check for a requested value), `leftOut` (the rules beside the table). And with the client's numbers: `totalN`, `searchN`, `replayN`.

## Ways to prove that `2 LO` is a result

The claim is the same, `Derives` at the source's own environment. The premise runs the search and then the check.

| Way | The search reads | The check reads |
| --- | --- | --- |
| `today` | successors | successors |
| `search only` | numbers | successors |
| `replay only` | successors | numbers |
| `boundary` | numbers | the same numbers |

`show any` and `show value` are the whole command. `wrong reading` passes `LO + 1` off as `LO`.

## Measures

Each line in a new process, three times (`show` once), one job, 9 GB of address space, 20 s; the median. Lean's normal limits: `maxHeartbeats` 200,000 and `maxRecDepth` 512; the command raises the depth for itself, as always. What doesn't end is counted apart.
Beside the time, how often the kernel unfolds `Val.num?` and `Val.ofNat`. `Readers.lean` lists the definitions that read a number, from the two replies.

## Rule for the advice

A change at one place is worth a proposal if it takes a third off `today` at 3,000. If only both together do, the smallest change has to serve all readers, and the report names them.

## Added after the run

The run showed that an input that no guard reads costs time in one place only, the test that the input is total. So I added `skipped`: the whole command on a reply without that test (`skipped_eq` proves that it is the same reply). It was run three times on all nine cases, `skipped.tsv` has the medians. `run.sh` runs it once with the rest.
