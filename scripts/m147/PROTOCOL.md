# Step M147: large requested values, fixed before the comparison

Question: `#logic_neg_find` answers a public input of 10^30 and fails for a requested value of 10,000. Which step fails first, for which way of writing the number, and what is needed so that it doesn't?

Base: main 16c38b1f (#1205), which has the repair for large inputs beside others (the first half of the brief, done in step LU4). Known before: step LU4's report says that writing `Request.value … (.ofNat 10000)` fails.
Seen while the files were written: the same at the depth of 512, and that `⟨input, .ofNat 10000, .ofNat 10000, none, false⟩` elaborates.

## Requests

`between` (`lo ≤ y ≤ hi`, result `y`), `spare` (two inputs, a sum) and `odd` (`a + a + 1`). Sizes n: 3, 300, 3,000, 10,000 and 10^30.

- **Input**: any result at `lo = n`, `hi = n + 1`; the value 2 there.
- **Value**: the value n at `lo = 1`, `hi = 2` (no), and at `lo = 1`, `hi = n` (yes).
- **How the value is written**: `.ofNat n`; `.succ (.ofNat (n - 1))`; `.ofNat (n / 2 + n / 2)`; a definition for the number; a definition for the value; and n successors made by a function, which nothing but counting can read (up to 10,000 only).
- **How the request is made**: `Request.value` as it is; with `total_value`; with step M147's lemma alone; the structure written out with `Total.ofNat n`.
- **Not defined**: the values `.bot` and `.succ .bot`, and a defined large value at an input that is `.bot`.

M138's six requests with 10^30 beside another input are asked first.

## Measured

Each request in a Lean process of its own, stopped from outside after 120 s or at 4 GB. `m147_phases` gives each step's end, time and heartbeats, for the search, for step M137's reading, and for the table. Then the
whole commands, five runs each, medians.

## Rules

- A request that is refused today because its value isn't defined must be refused with the new proof, and wrong evidence must be refused by the kernel. Otherwise the study stops and reports it first.
- The first failing step is the first whose end isn't a result, in the order of the commands.
- Losses over 100 ms are named. Budget: 30 minutes.

## Added after the measurements

- The table's part fails at 10,000 with every proof. `Val.num? (.ofNat n)` was then reduced by itself at the command's depth: 3,000 passes, 5,000 fails.
- One proposal, `default.patch`, was applied to a copy of the project and the whole project built there. `Trial.lean` and `trial.txt` are requests written as today, on that copy.
- The lemma alone is asked in the phases and not in the times.
- The review of the pull request found that the table's steps were those of `#logic_neg_find`, which tries more for the inputs than `#logic_neg_show`. All requests were traced again with both. `measure.py tables` now checks that the steps of `#logic_neg_show` end as the whole command does.
