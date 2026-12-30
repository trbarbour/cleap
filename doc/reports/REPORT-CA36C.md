# Report: step CA36C (value questions on the chain)

30 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA36.md` (PR 1571), CA36C · Trace [`doc/trace/CA36C.md`](../trace/CA36C.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36C/`](../../agda/clients/CA36C), [`agda/test/refused/CA36C/`](../../agda/test/refused/CA36C), [`agda/ca36c/`](../../agda/ca36c)

## 1. Answer

**`decide` finds one answer by depth that says "this draw isn't v" in every branch that is left, or proves that there is none.** The chain is CA35C's: x up to b, y up to x, z up to y. CA35C took such a question only where one bound was settled.

- **A success is exact.** The search with that answer has the outcome of the loops in which the draw has lost v in every branch, at every supply and fuel (`says-it`).
- **A failure is a proof.** For each depth and answer it names a branch where the draw doesn't come out as wanted (`Separates`).
- **"y isn't 1" with x at most 1 works,** with a "no" at depth 0. With x up to 2 it doesn't: x = 2 wants depth 1 and x = 1 wants depth 0.
- **CA35C's restriction is a proper part.** What fits there works here (`one-bound`), and the example with x at most 1 is refused there.

Nothing is installed.

## 2. The question, exactly

A branch is a value of the earlier draws that the old answers leave. It gives the draw a bound m, and there the value v has the depth m - v. `drop v d` is the draw `d` without v, in the old order, or nothing if v was all it had (`drop-values`).

An answer **says** the request in a branch if the draw that it leaves equals `drop v` of the old one. It **expresses** the request if it says it in all branches (`Expresses`).

The search for an answer is finite. No bound in a branch is above b (`offered`), and an answer at a depth from the bound on changes nothing (`too-deep`). So the depths 0 to b, with "no" and "yes", stand for all of them.

The new answer goes in front of the old ones, where it counts first.

## 3. The four verdicts

`verdict` gives one of these for every request, each with its proof.

| Verdict | Meaning | Example, x up to 2 |
| --- | --- | --- |
| `needless` | no branch offers v | y isn't 3 |
| `contradictory` | a branch offers nothing but v, and no answer empties a draw | y is all of x, and y isn't 1 |
| `said` | this answer works, and some branch has v | y isn't 1, x at most 1 |
| `apart` | every branch could do without v, but no one answer fits | y isn't 1 |

`contradictory` speaks of one branch. The other branches may still have rows, so the reply isn't "no rows".

**"z isn't 1" where y varies:**

| y | Bounds of z | Verdict |
| --- | --- | --- |
| at most 1 | 1, 0 | "no" at depth 0 |
| 2 or 0 | 2, 0 | "no" at depth 1. The draw up to 0 ends before it |
| 2 or 1 | 2, 1 | apart, depths 1 and 0 |

**A branch without v can be in the way.** Only x = 2 offers y = 2, at depth 0. A "no" there also takes y = 1 from the branch x = 1. So "y isn't 2" is apart, until x = 1 is taken out.

**Zero has no question of its own.** "y isn't 0" is a "yes" to the last question of the draw. It works if x is 2 and is contradictory if x can be 0.

## 4. How often

All requests with x up to 2, at most two answers about x and y at the depths 0 and 1, and v from 0 to 3: 73 lists of answers times four values for each draw.

| Draw | needless | contradictory | said | apart |
| --- | --- | --- | --- | --- |
| x | 144 | 19 | 129 | 0 |
| y | 121 | 73 | 65 | 33 |
| z | 107 | 67 | 40 | 78 |

Agda computes the table (`Count`). A separate Python model, which only compares lists of values, gives the same numbers.

By the Python model alone, the bound is settled in 37 of the 65 successes for y and in 6 of the 40 for z. The others are out of reach for CA35C's rule. The lists include repeated and opposite answers, so the shares say nothing about real requests.

## 5. For a user

`ask-without s l w v b t fuel` searches with the answer that `decide` finds, or gives nothing. `ask-right` proves both: the outcome that is wanted, or a separating branch for every answer. A cut search keeps its status, since the equation is about whole outcomes.

**Three refused files,** each with an accepted twin: `OneDepthForAll`, `EmptyIsNeedless` and `NoOutcome`.

## 6. Limits

- One exclusion and one new answer at a time. Two answers could settle some `apart` requests, and this step doesn't look for them.
- The answers in the runtime depend on depth only. A request that is `apart` needs a guard, or an answer that knows the branch.
- `decide` goes through all branches for each depth and answer. Nothing was compiled or timed.
- The order in which the test asks is still written by hand for this program, as in CA35C.

## 7. Reproducing this

- **File roles:** `Kept`, `Presets`, `Client` and `Verdict` hold the theorems. `Controls` and `Count` are computed cases, and no module of the core imports them. The refused files use `Controls`. `Count` takes about 20 seconds with its imports.
- **The audit:** `agda/caf2/run.sh roots $(cat agda/ca36c/roots.txt)`. Inventory: `agda/caf3/inventory/CA36C.tsv`. A copy of `Count` with 64 for 65 is refused, so that check runs.
- **The study's whole check:** `CLEAP_AGDA_BASE=001d878051e87f7514eb0b44309bd2989dde4260 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA35C is used as landed.
