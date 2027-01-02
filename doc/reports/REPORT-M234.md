# Report M234: a non-total predecessor

2 January 2027 · brief: `doc/TASK-LEAN-AFTER-1763.md`, M234 (PR 1816) · base: main at `f6540aed3`, with step M226A · trace: `doc/trace/M234.md`

**A `match` on `n + y` can now be read where `y` may have no value.** It looks at `n` first, as addition does, and at `y` only where `n` is 0. This is proved to change no value of the query, finished or not. Of 615 generated requests with at most eight cases all were answered and none wrongly. Without the rule, 77 of 215 were.

No public command changes. The command that writes the graph, `#m234_graph`, is private.

## 1. The problem

```lean
let y : N := atom!(3 ≤ hi) &> w
match add n y with | .zero => .zero | .succ _ => .succ .zero
```

With `hi = 1` the name `y` has no value, and so `n + y` has none. Step M226 writes a `match` as "the number is 0" or "the number is `p + 1` for a number `p`", which needs a value. But the source looks at `n` first. With `n = 1` the sum is a successor, the second branch doesn't ask for more, and **the query has the result 1**. M226 saw that it couldn't read this `match`, and left it alone.

## 2. The rule

`match n + y with | 0 => z | p + 1 => f` becomes

```
match n with
| 0     => match y with | 0 => z | p + 1 => f
| m + 1 => let p := m + y; f
```

- **`on_iff`: both have the same values in every environment.** Nothing is assumed of `y`. `sum_zero` and `sum_succ` are the two cases.
- A sum with a name, which is matched on twice, is opened at each `match`. Both get the same predecessor, because a sum of names has one best value (`best`, `sink_iff`).
- `p` stays a name. If the branch doesn't use it, it is left out, and `y` with it (`prune_iff`). If it does, its guards are the branch's.
- M226's two cases are still used where they suffice. The rule is used only for a `match` that they leave.
- **`split_iff`**: at total inputs the query so written has the same total results, both directions. `q.source` says it for each query's graph.
- Only `propext` and `Quot.sound` are used.

## 3. The cases of the brief (`Cleap/Tests/M234Tests.lean`)

| Asked for | What happens |
| --- | --- |
| A successor arm that **ignores** its predecessor | `ignores` at `n = 1`, `hi = 1` has the result 1. At `n = 0` it has none, and "exactly 1 more is enough" for `n`, "exactly 2 more" for `hi` |
| One that **demands** it | `demands`, the same query with `p` as the branch, has no result at `n = 1`, `hi = 1`. Only `hi` helps |
| **`n = 1` with a failing `y`, against eager evaluation** | proved with the source's rules alone: the first has the result 1, the second has no total result, and a reader that names the sum and asks for its value loses the first |
| Repeated matches | `twice` matches on one sum twice, with one predecessor; `deeper` on the predecessor again |
| Edited inputs | `ignores`, `demands`, `twice`, `deeper`, `partly` |
| Partial answers | `partly` has a product as its second way: a result of the first is found, and otherwise its cases are excluded one by one and the whole stays undecided |
| Eight cases | `eight` is read. `nine` stays as it was written |
| A value that isn't finished | the rule at `n = 1`, `y` without a value and the branch `succ p`: the value is "a successor of nothing known" on both sides |

## 4. Generated queries (`scripts/m234`)

The rules were written first. The truth is a loop over all values that looks at a sum's first part first and knows nothing of cases or graphs.

| | Queries | Requests | With at most eight cases | Answered of these | Wrong |
| --- | ---: | ---: | ---: | ---: | ---: |
| Seed 21 | 40 | 215 | 207 | 207 | 0 |
| Seed 22 | 40 | 208 | 202 | 202 | 0 |
| Step M226's seed 16 | 40 | 210 | 206 | 206 | 0 |
| Control: seed 21 with `#m226_graph` | 40 | 215 | 215 | 77 | 0 |

- **Seed 16 was asked with both commands.** Of 496 messages 477 are the same. The others are about two queries. `q16_2`, which step M226A left open, is answered now.
- **`q16_34` stays undecided.** With M226 it has three cases, one of them read. Now it has nine, so it stays as it was written, which has two ways, one of them read. Its replies say the same of that one. In another query M226's cases could be read where these are too many. So a reader for users should fall back to them, and not to the query as written.
- `#logic_neg_show` answers few of these queries, as for step M226.
- No times were taken.

## 5. First unmet obligation

**The public `#logic_neg_find` doesn't use the rule.** It proves its cases step by step (`M226Cases.Steps`), and would need two more steps there, for `open_` and `prune`, with the fallback of section 4. Their theorems are here. That changes a public command, so it is Tim's choice, and its time has to be measured first. I don't propose it now, since I know of no user's query that needs it. The ones here are generated or made for the tests.

## 6. Limits and premises

- The inputs are total, as for step M226. The requests of the public commands are so.
- At most eight cases. Opening a sum of k parts makes up to k + 1.
- Only sums of names, numbers and successors are opened. A `match` on a recursion stays unread.
- Proved: the rule, the cases and each query's graph. Evaluated by the kernel: the replies in `M234Tests`. Observed only: that the generated requests were all answered.

## Reproduce

```sh
lake build Cleap.Tests.M234Tests
python3 scripts/m234/measure.py ask 21 40 DIR && python3 scripts/m234/measure.py judge DIR/21.jsonl
python3 scripts/m234/measure.py before 21 40 DIR2 && python3 scripts/m234/measure.py judge DIR2/21.jsonl
python3 scripts/m234/measure.py old 16 40 DIR3 && python3 scripts/m234/measure.py judge-old DIR3/16.jsonl
python3 scripts/m234/measure.py same scripts/m234/data/m226_16.jsonl.xz scripts/m234/data/old16.jsonl.xz
```
