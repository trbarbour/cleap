# Report: step CA35C (a chain of three dependent draws)

30 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA35.md` (PR 1507), CA35C · Trace [`doc/trace/CA35C.md`](../trace/CA35C.md) · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` · Sources [`agda/clients/CA35C/`](../../agda/clients/CA35C), [`agda/test/refused/CA35C/`](../../agda/test/refused/CA35C), [`agda/ca35c/`](../../agda/ca35c)

## 1. Answer

**CA34B's description also serves a chain, where the third bound depends on the second draw.** In `chain` x goes up to b, y up to x and z up to y. The three places, their bounds and their separation all come from the evidence that `derive` makes. `derived` proves that answers by depth give the outcome of the loops, at every supply and every fuel: the same rows, order and status.

**A question about a value is taken only if the answers settle its bound, and only with that bound.** Then the outcome is what the values say (`meaning`). With any other bound the request is refused (`answered-right`).

Nothing is installed.

## 2. What is derived, and what is written by hand

| Part | CA34A and CA34Q, for `bundle` | Here |
| --- | --- | --- |
| Places of the draws | by hand, then compared with the description | **from the description only** |
| No two draws share a name | from the paths | **from the evidence** (`separated`) |
| Bounds | shown | shown: each one is the draw before it (`bounds`) |
| Names by depth, and that no two questions share one | by hand for y | the same for all three draws (`one-question`) |
| Places of the test and the sums | by hand | not needed, Agda's comparison ignores them |
| **The order in which the test asks** | by hand | **by hand** (`Search.searched` in `Chain.agda`) |

The last row is the form-specific proof that is left. It says that the test asks for x, then y, then z, and that each use of a draw sees the same number. That is about 45 lines for this program. The facts about the test itself (`minus` and `settled`) are repeated from CA34A, which keeps them private. A general proof would have to read the order of the questions from the source term.

## 3. The supported fragment

- **By depth, for all three draws:** "is it the k-th number below its bound?" Such an answer holds in all branches. No bound has to be known, and nothing is refused.
- **By value:** "in a branch where the draw goes up to m, is it v?" This needs 1 ≤ v ≤ m, and m has to be the draw's one bound after the answers. For x that is b. For y the answers have to settle x, and for z also y.

An accepted request means what its values say, without bounds or depths (`as-meant`). A refusal comes with a proof that some question doesn't fit.

## 4. Closed cases

x is at most 2. A row (x, y) pays x + y + z.

| Target | Without answers | "z isn't y" |
| --- | --- | --- |
| 2 | (2, 0), (1, 1) | the same: with y = 0 nobody asks about z |
| 3 | (2, 1), (1, 1) | (2, 1) |
| 4 | (2, 2), (2, 1) | (2, 2) |
| 6 | (2, 2) | nothing |

- **Two branches share a depth.** The one answer takes z = 1 where y is 1 and z = 2 where y is 2 (`shared`).
- **The bound 0 in the middle.** No answer about z does anything there (`no-question`, `zero-stays`). A value question with the bound 0 is refused (`below-zero`).
- **The wrong branch.** With x = 2 and y = 1, "z isn't 1" with the bound 1 takes the row for target 4. With the bound 2, that of the branch y = 2, it's refused. Its name would do nothing, and the row would stay (`if-taken`).
- **"y is 1" alone doesn't settle y,** since the search asks about 2 first. So a question about z is refused there too (`still-open`).

**Three refused files,** each with an accepted twin: `WrongBranch`, `OneBranch` and `Numeral`.

## 5. Limits

- One program. Another chain needs its own proof of the order of questions.
- The check of values wants one bound in all branches that are left. A question that would be right without it is refused too, such as "y isn't 1" with x at most 1.
- CA35B's statements (relative ones, and exclusions in one branch) aren't offered here.
- No program was compiled and nothing was timed.

## 6. Reproducing this

- The audit: `agda/caf2/run.sh roots $(cat agda/ca35c/roots.txt)`. Inventory: `agda/caf3/inventory/CA35C.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=7e6261fac493e606c37f0c6597398a549b8a5fa4 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA33B, CA33Q, CA34A, CA34B and CA34Q are used as landed.
