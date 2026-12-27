# Report: step CA26A (the shorter key list with both kinds of evidence)

26 December 2026 · Claude for Timothy Barbour · Brief [CA26A](https://github.com/trbarbour/cleap/pull/975) · Builds on [CA19F](REPORT-CA19F.md), [CA20F](REPORT-CA20F.md) and [CA23Q](REPORT-CA23Q.md) · Trace [`doc/trace/CA26A.md`](../trace/CA26A.md) · Base `aa683e36` · Sources [`agda/clients/CA26A/`](../../agda/clients/CA26A), [`agda/test/refused/CA26A/`](../../agda/test/refused/CA26A), [`agda/ca26a/`](../../agda/ca26a)

## 1. Answer

**The review is right: the sum's keys as evidence don't repair the shorter list for the solver.** On its example CA19F knows that the search is cut. CA20F and CA23Q, which give the solver the sum's keys only, say "unknown: too little fuel" with either evidence and with any of CA23Q's indexes. Agda computes this on a generated query.

**The reason is general.** The verdict of a fixed report doesn't depend on the order of the evidence. This is proved for every report. In the example the two kinds of evidence are the same three keys in two orders, so they can't differ, at any budget or fuel (`Controls.no-difference`).

**So the combined proposal can lose a known verdict and can gain one.** What decides is the query:

| Query | Lost against CA19F | Gained with all draws | Gained with the sum's keys |
| --- | ---: | ---: | ---: |
| `behind`, this example's, 3,675 requests | 4, with either evidence | 0 | 0 |
| `wider`, with a draw that the sum doesn't read, 6,888 requests | 0 | 18 | 1,164 |

The answers and the settled outcome are always right.

It is a study in the verified core. Nothing that landed is changed, and no code or proof of CA25A or CA25B is used.

## 2. The example

`behind t n a` draws `x`, which is `a` after each of `n` choices and else 0. Then it draws `y`, which is 0 or `a`, and pays `y + y + x = t`. For `behind 1 2 2` every sum is even, so there is no answer. `x` has the keys x₀ and x₁, and `y` has y₀. With fuel 1 the search is cut, and with fuel 3 it is exhausted.

| Solver's list | Budget | Nodes | Skipped, by the bit of y₀ | Verdict with either evidence |
| --- | ---: | ---: | --- | --- |
| x₀, x₁, y₀ (CA19F) | 2 | 3 | 1 | **cut** |
| y₀, x₀, x₁ (CA20F, CA23Q) | 2 | 2 | 0 and 1 | **unknown** |
| x₀, y₀, x₁ | 2 | 3 | 1 | cut |
| Any of the three | 3 | 2 | 0 and 1 | unknown |

After `y = 0` the sum can't be paid. The solver is told so by two constraints about the first key of its list, and before them comes the decision of y₀.

- **With y₀ first**, the second constraint clashes with that decision, and a budget of two is enough. The branch is skipped, and nobody sees its cut.
- **With x₀ first**, only the third one clashes. The budget is spent, the search walks into the branch and finds the cut.
- **A budget of three** finds the clash in every order. Then CA19F doesn't know the status either.
- **A budget of one** never finds it here, and all clients know the cut.

At each skip both keys of `x` are open and no fuel is left. So no list that counts them can call it exhausted.

## 3. What is proved

| Statement | Name in `Right` |
| --- | --- |
| Two orders of a list cost the same after any decisions, also if keys repeat | `same-price` |
| **So they give any report the same verdict, with its reason** | `order-is-free` |
| The same for two lists with the same keys, each once | `keys-are-enough` |
| And the same settled outcome, for each skipped subtree by itself | `same-finish` |
| If the sum reads every key that was drawn, both kinds of evidence say the same: CA20F | `one-evidence` |
| CA23Q, for any two choices of the indexes, and its verdict alone | `one-evidence-indexed`, `one-evidence-alone` |

**"Each once" is needed for the third one.** With a key listed twice, one report goes from exhausted to unknown, though the keys are the same (`counted-twice`).

**The order does matter for the solver.** That is the example, and the refused file `OrderForSolver`.

## 4. What was compared

The clients as they landed were compiled. For 10,563 requests the program prints eleven verdicts and five settled outcomes, and the nodes and skips of both reports. All agree with an account in Python: step CA18B's for the pruned searches, and for the settled outcome a second search without hints or a solver, written for this step.

| `behind`: budget | Known by CA19F, of 525 | Lost by the shorter list | Requests with other skips |
| ---: | ---: | ---: | ---: |
| 0, 1 | 525, 419 | 0 | 0 |
| 2 | 355 | 3 | 9 |
| 3 | 350 | 1 | 4 |
| 4 to 6 | 349 | 0 | 0 |

All four lost verdicts are "cut". The grid has up to four choices for `x`, targets to 6 and fuel to 4. Whether larger budgets lose a verdict for larger queries isn't asked here.

For `wider` with a budget of two or more, CA19F knows 618 of 984 statuses, the shorter list with all draws 621, and with the sum's keys 813.

## 5. What this means for the shorter list by name

1. **Better evidence and a safe solver list are two separate changes.** The first can only be judged on one report. The second decides which report there is.
2. **The third list in section 2 keeps CA19F's first key in front.** It gives CA19F's skips and verdict here. This is one example and no theorem.
3. A larger budget isn't a promise of a better verdict. CA19F itself knows the cut with a budget of two and not with three.

## 6. Limits

- **CA19F's programs only**: draws, then one test of a known target against a sum, then a pair of sums.
- **No time was measured.** The compiled program is for the comparison.
- The equality of the two kinds of evidence needs a sum that reads every drawn key. For other queries they differ, as `wider` shows.

## 7. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca26a/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca26a/run.py check'`: about three minutes. `run.py example` needs no Agda.
- `python3 agda/caf3/gate.py inventory --base aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
