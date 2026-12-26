# Report: step CA20M (certify the price of a second generated guard)

26 December 2026 · Claude for Timothy Barbour · Brief [CA20M](../TASK-AGDA-CA20.md) · Builds on [CA18B](REPORT-CA18B.md), [CA19G](REPORT-CA19G.md) and [CA19H](REPORT-CA19H.md) · Trace [`doc/trace/CA20M.md`](../trace/CA20M.md) · Base `790d90cb` · Sources [`agda/clients/CA20M/`](../../agda/clients/CA20M), [`agda/test/refused/CA20M/`](../../agda/test/refused/CA20M), [`agda/ca20m/`](../../agda/ca20m)

## 1. Answer

**Yes. The query with the fee has the same status rule as the payment without it: its search is complete exactly when the fuel is at least `b + c`.** Here `b` and `c` are the most coins of one and of two. Neither the target nor the fee matters.

- **The whole outcome is proved.** The pruned payments with this status are what the search of the generated tree returns, for every target, both bounds, every fuel and every budget of the solver.
- **The condition is small and can be reused: the guard's sum has to ask for both drawn numbers.** It is one Boolean, computed from the sum that CA18B reads in the generated term. CA11H's query meets it too, so one theorem now covers both.
- **It can't be dropped.** A guard that looks at one number only can reject early and then costs less. A number that is used three times is still paid for once. Both are generated queries here.
- **Other guards keep the settled status.** The client's theorem has no condition, so a guard that isn't certified gives a slower answer and never a wrong one.

## 2. The contract

`Client.paid g t b c k m` answers a guard `t = g`, where the sum `g` is over the two draws and the given numbers. `with-fee` is this client with CA18B's guard for the fee, `(y + suc y) + x`.

| Statement, for all targets, bounds and fuels | Name |
| --- | --- |
| **The status of the generated query with the fee is `rule b c m`** | `Right.fee-status` |
| **The client's whole outcome is that query's** | `Right.fee-right` |
| Any sum that asks for both draws has this status | `Right.status-right` |
| The client is right for any sum, certified or not | `Right.paid-right` |
| CA11H's query is a second case of the rule | `Right.change-status` |

The certificate for the fee is `refl`: Agda computes the condition from the sum.

## 3. The condition, and what it rests on

**Two things are needed.**

1. **The sum asks for both draws** (`Asked.asks-both`). How often, in what order, and with how many units between them doesn't matter.
2. **The two draws have places of their own**, so that they share no key. The generator sees to this for two draws.

**Why this is enough.** The search follows the sum from left to right. The first time that a draw is asked for, it costs its whole bound on the longest path. After that it is known and free. A wrong sum is noticed only behind the last item, because the generated subtraction goes on reading. So no path ends before both numbers are known, and the pair behind the guard costs nothing.

**How it fits with CA19H.** `after-both` says the same in a model with two draws in a fixed order. The fee asks for the twos first, and CA11H's query for the ones. `Status.along` proves it on the tree itself, in whatever order the sum asks.

**`zero-decides` reaches further, and is still only about the model.** It allows an early rejection as long as the number 0 still pays for everything. A guard like that isn't certified by my condition, and is settled.

**The exact scope of `Status.both-asked`:** guards `settled (minus t g) (pair x y)` with `g` a sum in CA18B's sense (variables, units and `+`), and `x` and `y` drawn by `upTo` from known bounds, each at a place of its own. All other numbers in scope are known. Unknown bounds, a third draw and other pairs behind the guard are outside.

## 4. Where a bound of this kind is wrong

| Query | What it breaks | Case | Price | `rule` asks for |
| --- | --- | --- | ---: | ---: |
| `partial`, generated: `t = 1 + x`, then the pair `(x , y)` | The sum doesn't ask for the twos | target 9, two of each: all rejected early | 2 | 4 |
| The same | | target 1, two of each: `y` is drawn after the guard | 4 | 4 |
| `threefold`, generated: `t = (x + suc x) + x` with one draw | One key, used three times | target 7, two ones | 2 | 4, with a bound for two uses |
| The fee's guard on two numbers at one place, by hand | Both numbers are asked for, but are the same key | target 7, two of each | 2 | 4 |

The two lines for `partial` show that its price depends on the target. So no rule in `b` and `c` alone fits it (`partial-early`, `partial-late`). The general claims are refuted by `no-rule-for-partial`, `no-rule-for-threefold` and `no-rule-for-same-place`.

## 5. The cases of the brief

At most four ones and two twos, so the price is six. All hold by `refl`, for the client and for the generated search where the table names it.

| Case | Target | Fuel 6 | Fuel 5 | Name in `Controls` |
| --- | ---: | --- | --- | --- |
| Below the fee | 0 | none, exhausted | none, cut; the reference too | `below-the-fee` |
| The highest payment | 9 | `(4 , 2)`, exhausted | `(4 , 2)`, **cut** | `highest` |
| Too high | 10 | none, exhausted | none, cut; the reference too | `too-high` |
| In between | 4 | `(1 , 1)` and `(3 , 0)`, exhausted | only `(3 , 0)`, cut; the reference too | `boundary` |

In the second line only the status shows that fuel is short. In the last one a payment is lost as well.

**Refused files**, each with an accepted twin: `NotAsked` (the theorem for a guard that asks for one draw), `PriceOfUses` (a price for each use) and `OneShort`.

## 6. The compiled client

GHC's counters say how often each function was entered. Payments and status were asked for, each in a process of its own.

| Guard; `t`, `b`, `c` | Fuel | Reference nodes: reference | Settled status | **Client** | Nodes of the pruned walk, settled and **client** | Skipped subtrees settled: settled status | **Client** |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Fee; 0, 120, 60 | 179 | 16,647 | 16,647 | **0** | 1 | 1 | **0** |
| Fee; 121, 120, 60 | 179 | 22,257 | 10,679 | **0** | 11,464 | 3,719 | **0** |
| Fee; 121, 120, 60 | 180 | 22,261 | 0 | **0** | 11,464 | 3,720 | **0** |
| Fee; 242, 120, 60 | 179 | 16,647 | 16,647 | **0** | 1 | 1 | **0** |
| Fee; 242, 120, 60 | 180 | 16,651 | 0 | **0** | 1 | 1 | **0** |
| Partial; 4, 4, 2 | 5 | 15 | 6 | 6 | 10 | 2 | 2 |

- **With the fee, the client walks once and settles nothing.** For the status alone it doesn't walk.
- **With the partial guard it settles as before**, as it should.
- All 19 cases are in [`recorded.txt`](../../agda/ca20m/recorded.txt).

**Results were compared too.** 21,887 requests agree with an account in Python that draws number by number and has no rule for the status. They cover 970 small payments with the fee and 590 with the partial guard, each with every fuel up to one more than enough and three budgets, and 20 large payments. Five wrong rules are all noticed, `b + c` for the partial guard among them.

## 7. Limits

- **Sufficient, not necessary.** Some guards outside the condition have the price `b + c` for some or all targets. They are settled.
- **The fee has no certificate for its source term**, unlike CA11H's query. The theorem ends at the search of its generated tree.
- **Counts, not times.** I measured no time or memory. The reference is much smaller here than for CA11H's query, 22,261 nodes and not 249,061, because the twos are asked first and the second use of them costs nothing. So pruning has less to gain, and I claim no speed.
- **CA20H had not landed** when I counted. This client doesn't use the function that it repairs. All figures are from base `790d90cb`.

## 8. Recommendation

1. **Use the rule for any guard that passes `asks-both`**, and the settled status for the rest. `paid` does this, and is right in both cases.
2. **Don't count uses, and don't count bounds, without the condition.** Section 4 has a small counterexample for each.
3. **For guards that ask for one draw only**, a price would have to depend on the target. I don't recommend this without a query that needs it.

No decision of Tim's is needed for this step to land.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca20m/run.py check'` compares and counts, in about ten minutes. CI doesn't run it.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca20m/roots.txt)`: exit 0.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit: all eight parts passed.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
