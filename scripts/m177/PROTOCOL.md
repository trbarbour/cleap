# Step M177: which evidence of the tables becomes a tree of splits, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1314.md`, M177. Tree: main 5a3df3da.

**The question.** The tables answer some requests with evidence by cases. Does it become a tree that Lean's kernel accepts? Is what the tree excludes right, and is it as much as could be said? What isn't converted, and why?

**Known before this was written.** Twelve requests about eight queries were tried with `#logic_m177` while the conversion was written. Removing the splits that aren't needed (`Tree.prune`) was added after the first look, because `least` was then only excluded at the value itself.

## The requests

Every query of `M177Client` and of the clients of steps M6 to M11, M13, M15 and M38 that has a table and one number as result. `run.py` reads them from the Lean files, so nothing is written twice. For each query there are up to 5 choices of its inputs, drawn from 0 to 6 with seed 177. Each is asked about the values 0 to 9 and
about any result. The table's own answer is used, as the user gets it. No evidence is written by hand.

## How the answers are judged

`run.py tables` tries all unknowns up to 12 (up to 8 for five or more unknowns), without Lean.

- **A result inside what a tree excludes is a failure**, with all guards or with the shown guards alone.
- **Evidence of a supported form that isn't converted, or a tree that is refused, is counted** with its reason. It is no failure, but it is listed.
- **How much is excluded** is compared with all that the search without Lean finds: nothing up to the value, nothing from the value on, no result at all, or neither. A smaller claim is right and is counted as narrower.

No tree that is written by hand counts here. Those are in `Cleap/Tests/M177Tests.lean` only.

**After the review** the search without Lean was made complete where the guards bound every unknown, and says where it isn't. "Narrower" is counted only from a complete search, and "as wide as possible" only from results that were found. No request was asked again. One of 26 narrower trees was as wide as possible (`twoWays`, 4 = 9: the result 13 was above the limit of 12).

**After the first run** (2,145 requests, none wrong) two things were changed, and everything was asked again: evidence of the rule `valueGuard` is converted too, and a value without rows is named as the reason, which was "the nodes don't fit the guards" before.

## Time

`run.py time`, one process alone, five rounds: reading the table's answer, the conversion and the kernel's check together, for every tenth converted request. Nothing that is offered to users gets slower, so there is no threshold.

One JSON line for each request is kept in `runs.jsonl` and in `times.jsonl`.
