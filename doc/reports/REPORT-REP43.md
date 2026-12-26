# Report: step REP43 (can one client that chooses replace two fixed tests?)

26 December 2026 · Claude for Timothy Barbour · Brief [REP43](../TASK-LEAN-AFTER-692.md) · Base `7377f536` · Lean 4.36.0 · New modules `Cleap/Bridge/REP43{Full,Says,Plan,Toss}.lean` · Tests `Cleap/Tests/REP43{Witness,Three}.lean` · Trace [REP43](../trace/REP43.md)

## 1. Answer

**Yes, one client can replace two fixed tests, but it doesn't have to choose.** A fixed order that asks for all fields that are left does it. Choosing the next question by an answer adds nothing: in every deciding family, each client that chooses can be replaced by one fixed order.

The setting is that of REP29 and REP32: three shared bits, a piece that gives a bit `y`, and a client that shares both. An *order* `(g, y, t)` asks for the fields `g`, then `y`, then the fields `t`. A family *decides* if two pieces that agree in all of its members, in any one environment, agree for every client.

| Family for three fields | Clients | Most questions in one | All questions |
| --- | --- | --- | --- |
| REP32, the least within REP29's 26 orders | 23 | 4 | 68 |
| **`eighteen`, fixed orders** | **18** | 4 | 57 |
| clients that choose, at the least | 18 | 4 | |

* **Upper bound** (`eighteen_iff`): 18 fixed orders decide every client.
* **Lower bound** (`least`): a deciding family of clients that choose has 18 members or more. Fixed orders are among them.
* **Replacement** (`usual_paths`, `swap`): take any deciding family, and any client in it that chooses. Its path under the usual answers, fields `true` and result `false`, can stand in its place as a fixed order.
* **The criterion** (`decides_iff`): a family of the 38 orders decides exactly if `enough` computes `true`.

**The surprise.** REP29 left out the orders that ask for every field after `y`, because they follow from the others. REP32's 23 are the least *among those that are left*. But the orders left out can do the work of several others: `(x₁, y, x₂, x₃)` replaces both `(x₁, y, x₂)` and `(x₁, y, x₃)`, and `(y, x₃, x₂, x₁)` replaces three orders in `eighteen`. REP29 and REP32 are right as stated. Section 5 says what this means for REP38 and REP45.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The class, fixed first

A `Plan` is a tree. At each node the client asks for one bit, a field or `y`, and goes on in one of two ways by the answer. Its type says that no bit is asked for twice, and gives a limit `n` on the questions.

| Fixed before comparing | |
| --- | --- |
| What is returned | the answers in the order of the questions, filled up to `n` bits |
| What else is seen of a run | which choices it made, in their order, and what is left of the list of alternatives |
| Cost | the number of clients, and the most questions that one run can ask, counted apart |
| Not allowed | a choice of the client's own; running the piece again |

So a client returns one path of one run, with four questions at most (`four_questions`). `plan_client` ties the class to real programs: `Plan.tm` is a term of the source language, and it agrees on two pieces exactly if they answer its questions alike.

## 3. Why 18 are enough

After `y` there are two cases (`one_known`). Either the environment is in one state in both programs, and nothing can differ later. Or some field `m` is known in both, with the same value. Then `m` can be put into any later order, or taken out of it, and the comparison says the same (`Known.without`).

So an order needs no test of its own if, for each field `m` that is left, some tested order is the same apart from `m`. `enough` computes this, and `enough_client` proves it for any number of fields in any nesting. For three fields it asks for a member in each of 29 groups:

| Groups | Number | Members |
| --- | --- | --- |
| `(g, y)` | 8 | itself |
| `(y, a, b)`, with `c` anywhere or not at all | 6 | 4 each |
| `(y, a)`, with `m` before it, after it or not at all | 6 | 3 each |
| `(x, y, a)`, with `m` before it, after it or not at all | 6 | 3 each |
| `(x, x', y, a)` | 3 | itself |

A full order is in several groups at once. That is where the saving comes from.

## 4. Why no fewer are, and why choosing doesn't help

**Fixed orders.** For each group there are an environment and two pieces that agree in all of the 38 orders outside of the group, and differ in it (`splits`). The numbers add up: 8, then 4 for the orders that begin with `y` (`not_three` goes through all triples), then 3 and 3.

**Clients that choose.** Two theorems carry this.

1. `by_paths`: if every path that the answers can take agrees as a fixed order, then the client agrees. So a client that chooses sees no more than its paths do. This holds for all runs, without a bound, and it isn't obvious: two programs can agree on a whole path and yet give one answer after different numbers of choices.
2. `demands_says`: some answers can't vary, and that can be read from the text of the program (`says`). In the witnesses every field answers `true` and `y` answers `false`. They differ only in how many choices are made, and when.

With such pieces a client that chooses has one path, and it sees a difference only if that path is in the group (`misses`). Four groups need an answer that does vary. There it is the last of four questions, and after it there is nothing left to choose.

So the obstruction is this: **the difference that a test must find need not show in any answer.** A client can't choose by something that it isn't told.

## 5. What follows for four and five fields

* **REP38's 84 orders for four fields are the least within REP29's 108 only.** With orders that ask for every field, 57 are enough (`four_decide`). The 57 are proved to decide. That they are the least is not shown.
* **REP45** should therefore search among all orders, not only among those of `parity_iff`. `enough` gives the upper bound for five fields too, by computation. The brief already allows "replacement by tests omitted from the upper bound". This is a case where it matters.
* I kept REP29's and REP32's procedures and statements as they are.

## 6. Controls

* **An answer that never varies** (`hidden`). The client asks for `x₁`, for `y`, and then for `x₂` or `x₃` by the answer to `x₁`. In the pieces of one group `x₁` is always `true`. The client agrees on them, and the fixed orders `(x₁, y, x₃)` and `(x₁, y, x₂, x₃)` don't. So it can't replace the two orders of its paths beside the other 21 of REP32. The one fixed order `(x₁, y, x₂, x₃)` can.
* **Outside of the class, the count means nothing** (`two_in_one`, `tossed`). A client may toss a coin of its own and then ask in one of two orders. A test looks at every list of alternatives, so this one client agrees on two pieces exactly if both orders do. Repeating this would pack all 18 into one client, though each run still asks the questions of one order. This is the first obstruction to an unrestricted lower bound, and the reason for the row "not allowed" in section 2.
* **Two fields:** seven orders instead of eight.
* **Taking a member away:** without `(y, x₃, x₂, x₁)` the other 17 aren't enough, and two of the three orders that it replaces don't make up for it.
* **A second reading:** `scripts/rep43/orders.py` shares no code with Lean. It runs all witnesses against the 38 orders and finds the 29 groups. It then runs 9,436 trials of clients that choose, a fixed sample. 503 see a difference, each on its usual path as proved. Going through all families that meet the groups, it finds 48 of size 18 and none smaller. The number 48 comes from this program and the criterion, not from a theorem.

## 7. Recommendation

* **Keep the 26-order procedure as it is.** No client needs the change today, and a longer order costs more in one run.
* **For proofs by hand** that two pieces agree beside three fields, use `eighteen_iff`: 18 goals instead of 23.
* **Don't build clients that choose** in order to save tests.

## 8. What is left

* Clients without a choice of their own that return less than their answers, or that ask for a bit again. On paper they see no more than a plan does. This isn't proved.
* The least number for four or more fields, results of other types than a bit, and clients that run the piece at each use.
* **Trust.** As in REP29: the theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6).
* `Known.put`, `Known.take`, `known_of` and `one_known` are also in REP38 (PR 712), which was pending. They have another namespace here. Once both have landed, one copy can go.

## 9. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI. The four modules under `Cleap/Bridge` build in about four seconds together, the witnesses in about 20 and the results in about 5.

```text
lake build Cleap.Tests.REP43Three
python3 scripts/rep43/orders.py
```

**Shared files changed:** none by hand. The modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
