# Report: step M68 (when a failed elimination order can be reused)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-726.md`, M68 (PR 754) · base: main cf83846a, Lean 4.36.0 · proofs: `Cleap/Bridge/M68Reuse.lean`, `M68Thin.lean` · tests: `M68Tests.lean` · trial: `scripts/m68/trial.py` · trace: `doc/trace/M68.md`

**Proved: if step M43 tried every order and none comes to the end, then none does after rows are added.** It holds for the same hidden unknowns and the same limit on rows or a smaller one (`find_reuse`).

- **Only the coefficients count.** The constants of the rows may change, and the rows may be listed in any order.
- **If no unknown was refused for the number of rows, the limit doesn't matter**, and neither does how often a row is there (`find_reuse_any`). Step M43's reply says which case it is.
- **After step M42's thinning it depends on the rule.** With `simple` it still holds, and that is proved (`thin_reuse`). With `pointwise` it is false: `1 ≤ a + 2t` fails, and with `1 ≤ a + t` added there is an order.
- **The greedy search has no such property**, and a search that ran out of links isn't a failure.

A failure says that this method has no order. It says nothing about the solutions. No cache is made, step M59 isn't used, and no rule, table, command or default is changed.

## 1. Why it holds

Step M35's driver stops for two reasons: a coefficient other than 0, 1 and -1 at the unknown whose turn it is, or too many rows after it.

1. **The driver reads coefficients only** (`go_goes`). The constants are carried along and never decide anything.
2. **One elimination keeps a part a part** (`Within.link`). Say the old rows are some of the new ones, in any order, each at most as often. The rows without the unknown are filtered, so they stay a part. Each lower bound is added to each upper bound, so the sums of the old rows are among those of the new ones, at most as often.
3. **So both obstructions stay.** A coefficient that is in the way in the old rows is there in the new ones at the same moment. And the new rows are at least as many.

This gives `goes_fewer`: an order that comes to the end with more rows does so with fewer. The statement on failures is its contrapositive, with step M43's `find_exhausted`.

**The two reasons need different things.** For a coefficient it is enough that a row is there at all (`clear_subset`). For the number of rows it matters how often: `atLeastTwo` has an order within 6 rows, and none if one of its rows is there twice (`repeated`).

## 2. The key

What a stored failure would have to say, and when it answers a new request:

| Part | Condition | What goes wrong without it (`M68Tests`) |
| --- | --- | --- |
| Which columns there are, and which of them are hidden | the same set. Their order doesn't matter | `other_unknowns`: `s` alone can't go from `2s ≤ t`. After `t` it can. A larger set isn't covered, and a smaller one isn't either |
| Coefficients of the rows | the old ones are a part of the new ones, counted with repetitions | `not_backwards`: fewer rows can have an order. `repeated`: a repetition counts |
| Constants | not part of the key | |
| Limit on rows | at most the old one | `limit_matters`, `no_larger_limit`: a failure within 5 rows, an order within 6 |
| The second number of the reply, for too many rows | if it is 0, any limit will do, and repetitions don't count | the same example has 1 there |

| Policy or reply | Can a failure be used again? |
| --- | --- |
| `Reach.all`, any policy for the order of the candidates | yes. The policy only sorts, and all are tried. The new request may use another one (`find_again`) |
| `Reach.one`, greedy | **no**. With `t ≤ a` added, `fewest` starts with the other unknown and finds an order (`greedy_differs`) |
| `links` | **no**: not everything was tried (`links_differ`) |
| `places` | not a statement about the rows |
| An order that was found | not covered here. By `goes_fewer` it still works for fewer rows, and not for more |

## 3. After thinning

Step M42 leaves out rows that say nothing new, at the start and after each elimination. An added row can then make an old one go.

| Rule of step M42 | A row goes if | More rows can help? | Evidence |
| --- | --- | --- | --- |
| `simple` | it always holds, or another has the same coefficients and asks for as much | no | **proved**, `thin_reuse` |
| `pointwise` | it always holds, or another is at least as large in each coefficient and in the constant | **yes** | **counterexample**, `stronger_helps` |
| `duplicates`, `weaker`, `natural` | one part of `simple` | none found | 25,000 random systems, not proved |

- **Why `simple` is safe:** the row that stays has the same coefficients as the one that goes, so an obstruction stays too. Different rows have different coefficients after it, and this is what makes the count of rows work.
- **Its key needs the constants**, unlike step M35's. `0 ≤ a + 2t` always holds and goes, and `1 ≤ a + 2t` stays (`constants`). It is enough that each old row has a new one with the same coefficients and a constant at least as large (`Under`). Repetitions don't count.
- **The counterexample is as small as it can be**, one unknown to take out and one row. `1 ≤ a + 2t` has a 2 in the way. The new row `1 ≤ a + t` implies it, `pointwise` removes it, and `t` goes.
- **This narrows what the review expected.** It gave the implication after thinning as false in general. That is right for `pointwise`, which its example uses.

In the random trial 199 of 8,414 failures with `pointwise` had an order after one more row. For the five other rules it was none of 11,356 or more.

## 4. What this suggests

- **P1. If failures are ever stored, use step M35 or `simple` for the exhaustive search**, with the key of section 2.
- **P2. Store the number of refusals for too many rows with the failure.** Where it is 0, one entry covers every limit.
- **P3. Don't store failures under `pointwise`**, of a greedy search, or after the links ran out.
- **P4. Whether storing pays isn't studied here.** It needs a use where rows are added one after another. Comparing the coefficients also costs something.

## 5. Checks, trusted inputs, and what is open

**Open:** the three rules without a proof; steps M44 and M53, which take out other coefficients and end in other ways; renamed columns, where the same failure would hold for a renamed key.

**The trial:** `scripts/m68/trial.py`, ten seconds. It is a model of the drivers in Python, and serves only as the evidence for those three rules.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `mypy --strict` on the script. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M68Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel.
