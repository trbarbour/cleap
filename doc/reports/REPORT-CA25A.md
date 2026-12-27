# Report: step CA25A (can fewer keys lose a known verdict?)

26 December 2026 · Claude for Timothy Barbour · Brief [CA25A](https://github.com/trbarbour/cleap/pull/927) · Builds on [CA19F](REPORT-CA19F.md) and [CA20F](REPORT-CA20F.md) · Trace [`doc/trace/CA25A.md`](../trace/CA25A.md) · Base `a5558f9c` · Sources [`agda/clients/CA25A/`](../../agda/clients/CA25A), [`agda/test/refused/CA25A/`](../../agda/test/refused/CA25A), [`agda/ca25a/`](../../agda/ca25a)

## 1. Answer

**Yes, they can, so the conjecture is false.** CA19F gives its solver the keys of all draws. CA20F gives it the keys of the sum only. With the same budget, fuel and evidence, CA19F can know a status that CA20F doesn't. Agda has such a query for each solver budget from 1 to 4 (`Controls.loses-one` to `loses-four`). In the Python account the same family goes on to 7, which is as far as I tried.

**The answers and the settled outcome are never affected.** What is lost is that the status is known at once.

**The cause is one key.** Where a sum can't be paid any more, the hint says so by a contradiction about the *first* key of the list. The two lists can begin with different keys. Everything else that the two solvers are told is the same.

**One key repairs it.** Put the first key of all draws in front of the sum's keys. Then the answers and the verdict are CA19F's for every query, budget and fuel (`Right.safe-same`). That is at most one key more than CA20F has.

**CA20F's list as it is loses nothing in three cases**, for every query and fuel (`Right.never-lost`):

| Case | In Agda |
| --- | --- |
| The sum reads no key | `no-keys` |
| Both lists begin with the same key | `same-first`, for any budget |
| The budget is at least 2, and at least the heights of the sum's numbers added up | `budget` |

The third case covers the usual budget of the earlier steps, 1,000,000, for every sum whose heights add up to less.

It is a study in the verified core. The runtime, the generator and the landed packages are unchanged.

## 2. The smallest case for budget 2

`late t n a` draws `x`, then `y`, and pays `t = y + (y + x)`. For `late 1 2 2` the draw `x` is 2, or 2, or 0, by two choices, and `y` is 0 or 2. All sums are even, so nothing pays 1. The fuel is 1 and a check of the solver looks at two constraints.

| List | Keys, in order | Nodes | Skipped | Verdict |
| --- | --- | ---: | --- | --- |
| All draws (CA19F) | **x₀**, x₁, y₀ | 3 | after `y = 2` | cut |
| The sum's (CA20F) | **y₀**, x₀, x₁ | 2 | after `y = 0` and after `y = 2` | **unknown** |
| One key more | **x₀**, y₀, x₁ | 3 | after `y = 2` | cut |

The search opens `y` first. After `y = 0` both solvers hold the same fact, `y₀ = 0`, and are told the same needed bits, and then a contradiction. In CA20F it is about `y₀`, which is decided already, so its first half clashes at once. In CA19F it is about `x₀`, which is open, so both halves are needed, and the budget ends before the second. CA20F refutes the branch. CA19F walks into it, finds no fuel for `x`, and so knows that the search is cut.

**Knowing less comes from doing better.** The shorter list skips more, and a skipped subtree needs evidence that the fuel was enough. One key has fuel here, and two are open. CA19F has the same effect by itself: with budget 3 it skips the branch too, and then it doesn't know the status either (`more-budget`).

For a budget of `k` the family is `late 1 (2k - 2) 2`. For budget 1 it is `late-twice 3 1 2`, with `x` paid twice.

**Both statuses can be lost.** The queries above lose "cut". In the Python account, `x + x = 0` at budget 1 and fuel 1, with an unused draw in front and a number that asks the same key twice, loses "exhausted". I didn't replay that one in Agda.

## 3. What is proved

For every program in CA19F's syntax, every offer, supply, environment, budget and fuel:

| Statement | Name |
| --- | --- |
| Two solvers with different lists agree at each check, if the contradiction does no harm (`Hint`) | `Twins`, section 2 |
| Then their searches skip at the same places, with the same decisions and fuel, and the walked parts end alike | `Twins.twins-search-alike` |
| It does no harm if both lists begin with the same key, or if the check reads all that it is told | `Right.alike-by-first`, `alike-by-budget` |
| A hint is never longer than the sum's heights together | `Right.bits-short` |
| **In the three cases a status known by CA19F is known by CA20F with all draws as evidence, and it is the same** | `Right.never-lost` |
| **With one key more: the same answers and the same verdict as CA19F, always** | `Right.safe-same` |

**The solver states.** The brief asks to relate them where a branch is refuted. The two stores name the unknowns differently, so they aren't equal. `Facts` says that each store knows the same decided keys with the same bits and nothing else. A check refutes in the one if and only if it refutes in the other, or else the branch is behind a contradiction and `Hint` decides. The proof doesn't assume that the two searches skip the same subtrees. That is its result, under the conditions, and section 2 shows it false without them.

**In the first case the skipped places can differ.** With no key in the sum CA20F skips nothing. Then it knows the status always, sometimes where CA19F doesn't (`Controls.gains`).

## 4. The cases of the brief

| Case | Where | Result |
| --- | --- | --- |
| Repeated keys | `late` pays `y` twice; CA19F's `weighed-in` | Lost; nothing lost |
| An unused draw | `spare`; CA19F's `wider` | Lost; nothing lost |
| A carried draw, for the answer only | `shown`; CA20F's `carried` | Lost; nothing lost |
| An exhausted solver budget | Budget 0: nothing is refuted, nothing is skipped | Nothing lost |
| No evidence | `without-evidence` | CA20F says "no evidence", also with one key more |
| Neighbours | One step of budget more or less, more fuel, the draws in the other order | Nothing lost |

An unused draw matters because it can own the first key of the longer list. `spare` and `shown` lose the verdict in an order of `x` and `y` that is safe without the unused draw.

## 5. How often

8 queries, small arguments, budgets 0 to 6, fuel 0 to 4: 28,000 queries, compiled, and compared with an account in Python (answers, verdicts, nodes, constraints, number of keys, for the three lists: 336,000 requests).

| Query | Lost with budget 1 | 2 | 3 | 0, or 4 to 6 | Of, for each budget |
| --- | ---: | ---: | ---: | ---: | ---: |
| `late` | 0 | 3 | 1 | 0 | 525 |
| `late-twice` | 4 | 3 | 1 | 0 | 525 |
| `early` | 0 | 0 | 0 | 0 | 525 |
| `spare` | 0 | 3 | 1 | 0 | 525 |
| `shown` | 0 | 3 | 1 | 0 | 525 |
| `wider`, `carried` | 0 | 0 | 0 | 0 | 525 each |
| `weighed-in` | 0 | 0 | 0 | 0 | 325 |

- **With one key more: none lost, none gained**, as proved.
- **The zeros for budgets 4 to 6 are due to the small arguments.** The family needs more choices there: `loses-four` has six.
- **Queries whose draws are all "up to" a number lost nothing** here. That is only tested. I have no proof of it for small budgets.
- CA20F gained one verdict, for `late-twice` at budget 1.

**The work of one key more**, over all 28,000 queries:

| List | Nodes | Constraints | Keys |
| --- | ---: | ---: | ---: |
| All draws | 106,147 | 111,015 | 97,825 |
| The sum's | 105,996 | 107,870 | 75,775 |
| One key more | 106,147 | 109,903 | 85,085 |

## 6. Limits

- **CA19F's programs only**, and evidence from all draws. Whether the sum's keys as evidence keep each verdict is CA25B's question.
- **The proof fixes this solver**: CA15E's store, its order of work, and the place of the contradiction in CA18B's hints. Another way to announce a contradiction would need another proof. One that fails at once, without a key, would remove the cause.
- **No theorem that every budget has a counterexample.** Four in Agda, seven in Python.
- **`safe-keys` computes the keys of all draws** to take the first one, and the evidence needs them anyway. No times were measured, so I don't claim that it is as fast as CA20F.

## 7. Recommendation

1. **If the shorter list is offered, use it with the one key more.** Then it can stand behind CA19F's interface without a change that a user could notice. That was the open question in the earlier steps.
2. **Don't rely on a large budget alone** unless the condition is checked. `reach` computes it.

Adoption is Tim's decision. This step needs none in order to land.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca25a/run.py check'`, about four minutes. The output is in [`recorded.txt`](../../agda/ca25a/recorded.txt).
- `python3 agda/ca25a/run.py budgets`: the family for budgets 1 to 7 and the lost "exhausted", in the account alone.
- `agda/caf2/run.sh roots $(cat agda/ca25a/roots.txt)`: exit 0.
- `python3 agda/caf3/gate.py inventory --base a5558f9c4fc1f028983c2952829f9404ea8a0f84`: passed.
- Three refused files, each with an accepted twin: `OtherFirstKey`, `SmallBudget`, `ShortIsSame`.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Trusted: Agda, GHC for the comparison, and the account in Python.
