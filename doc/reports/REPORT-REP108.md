# Report: step REP108 (`justified` and `exact`)

27 December 2026 · Claude for Timothy Barbour · Brief [REP108](../TASK-LEAN-AFTER-1017.md) (PR 1033) · Base `aa817e4e` (PR 1101), which has [REP96](REPORT-REP96.md) (PR 1019), [REP91](REPORT-REP91.md) (PR 986) and [REP101](REPORT-REP101.md) (PR 1057) · Lean 4.36.0 · New module `Cleap/Bridge/REP108Agree.lean` · Tests `Cleap/Tests/REP108Queries.lean`, `Cleap/Tests/REP108Client.lean` · Trace [REP108](../trace/REP108.md)

## 1. Answer

**On the common fragment the two clients agree.** If REP91's `countQuery` accepts, then its `exact` is REP96's `justified` at the same fuel and budget, and the numbers are the same, exact or not (`accepted`).

**The way back needs two more facts** (`exact_iff`). At the root and at a positive fuel, `countQuery` gives an exact count if and only if:

1. REP96's client is justified,
2. the text is in the common fragment (`joined o` is there), and
3. the caller's list of unknowns is the text's own world.

`justified` alone gives neither the second nor the third.

**`justified` is simpler than its definition**, for a generated query. REP96 gives this answer if the counts add up to the world, or if nothing waits and no match was cut. The first case is contained in the second (`justified_iff`), at every fuel, zero included. From fuel 1 on `justified` is just `exact` (`justified_fueled`), and `explored` never comes (`never_explored`).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The hypotheses

| Hypothesis | Where it is needed | Status |
| --- | --- | --- |
| Agreement: `Follows q o` | the judgement, and that the numbers are those of the text | `agreement% q` proves it for each query. **`countQuery` doesn't check it**, and `countQuery_iff` doesn't need it |
| Reader: `reads o = true` | the judgement takes it as an argument | in the common fragment it always holds (`joined_reads`, REP101). Outside it stays a premise |
| Common fragment | `countQuery` only | computed by `joined`. Coins, values in equalities and named expressions are outside |
| World | `countQuery` only | checked against the text. `worldOf_joined`: the two steps derive the same list, names, types and order |
| Fuel | `countQuery` starts at 1 | by its type. The judgement takes 0 too |
| Root | both clients | built in |

**REP91's exactness theorem follows from REP96's** (`exact_justified`): the count is right by the judgement, without counting the translated text. Its statement is the same.

**Why the first test adds nothing.** The assignments of the answers, the cut paths and the waiting paths are together at most the world (`books`). If the answers have them all, the others stand for none. In a generated query every path stands for at least one assignment (`path_size`), so there is no other path. With an empty type this fails: REP96's `cut_and_right` is justified beside a cut.

## 3. The tests

Counts are written as `true` and `false`.

| Case | REP96's client | REP91's client | Text |
| --- | --- | --- | --- |
| `early`, fuel 1, nodes enough | justified, 5 and 1 | exact, 5 and 1 | 5 and 1 |
| `early`, fuel 1, 3 nodes | bounds, 4 and 0 | not exact, 4 and 0 | 5 and 1 |
| `coins`, fuel 0 | justified, 3 and 1 | can't start | 3 and 1 |
| `coins`, fuel 1 | justified, 3 and 1 | refuses the text | 3 and 1 |
| `early`, list short, long or in another order | justified: it takes no list | refuses the list | 5 and 1 |
| `tail`, fuel 0: a live cut | explored, 0 and 0 | can't start | 2 and 0 |
| `cutFails`, fuel 0: a live cut | explored, 2 and 2 | can't start | 2 and 2 |
| `dead`, fuel 0: a live cut | explored, 0 and 0 | can't start | 0 and 0 |
| `tail`, fuel 1, 3 nodes | bounds, 2 and 0 | not exact, 2 and 0 | 2 and 0 |

* **Right numbers are no evidence.** In the last three rows they are those of the text, and no client vouches for them. So neither theorem has a converse from the numbers.
* **A wrong world** (`wrong_world`): the raw client of REP69 calls 3 and 1 exact for `early`, without a cut. So REP96's premises can't be proved for that list (`no_setting`).
* **Another place** (`other_place`): `early` started at `[1]` in the root's world gives 16 and 8, called exact. That has no `Setting` either. In the world of its place the numbers are 5 and 1.
* **With no run** (`early_always`): `countQuery` is exact, with 5 and 1, at every positive fuel and from the text's node bound on.
* **No list helps the coins** (`coins_never`), at any fuel and budget.

## 4. What is not claimed

* **The root only.** For the right world at another place there is a computation for one query and one place, and no theorem.
* **No new fragment.** Coins stay outside `countQuery`. The equivalence says what is missing and doesn't supply it.
* **`books` is close to REP107's `search_mass`** (PR 1104, open), which counts the rest exactly. An inequality is enough here, so this step doesn't depend on that one. One of them can go when both are in.
* **First unmet obligation:** a `Setting` for a generated query at any place, in the world of that place. Step REP97 names the same gap.
* **Trusted:** Lean's kernel, `source%` as the reader of the queries, and the meaning of the text.

I propose no change to the library.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,053 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 93,054 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP108Client
```

The three modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
