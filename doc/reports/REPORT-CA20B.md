# Report: step CA20B (sharing the route of a conditional plan)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA20.md`](../TASK-AGDA-CA20.md), CA20B · Trace [`doc/trace/CA20B.md`](../trace/CA20B.md) · Base `790d90c` · Sources [`agda/clients/CA20B/`](../../agda/clients/CA20B), [`agda/test/refused/CA20B/`](../../agda/test/refused/CA20B), [`agda/ca20b/`](../../agda/ca20b)

## 1. Answer

**One walk over the plan gives exactly what CA19B's `from-store` gives, and never does more of the work counted here.** I recommend it in place of the list of branches wherever a plan is run.

`from-store` starts each branch at the root again. `Shared.shared` goes down the plan once. It carries the decisions and the fuel that is left, asks the solver at a block it reaches if the fuel is enough, and stops with one cut at a split it can't pay for.

- **Fewer looks at splits.** A full tree of 256 blocks takes 255 looks instead of 2,048. A stem of 100 splits takes 100 instead of 5,150.
- **The same number of solver calls.** That is proved. The saving is in the routes and the prices, and not in the solving.
- **What isn't reached isn't made.** With no fuel, a plan of 2^60 blocks takes one look. The list of branches didn't finish in 20 seconds.

The number of solver calls can still be exponential in the depth, as it is for the search.

## 2. The contract

A solver here is a function `s` from a block's decisions, keys and guards to its rows. `Listed s` says that these are CA18D's `consistent-models`, in order. For every such `s`, every plan `p`, fuel `f` and list `δ` of earlier decisions:

| Statement | Name |
| --- | --- |
| The walk is CA19B's `from-store`: answers, their order and number, and the status | `shared-exact` |
| It is `Kics.Runtime.search` on the plan's tree | `shared-search` |
| So every finite tree can be run this way, given one spare result for its failures | `shared-any` |

The proof goes by the plan to the search, using CA18D's `at-every-fuel` at a block. CA19B's `exact-plan` then gives `from-store`.

**The two translations.** (As of 26 December. Since the 27th CA19B uses CA19A's conditions, and `SameConditions` compares them with the earlier ones.) CA19A's `added` and CA19B's `told` tell the store of repeated keys by different conditions. For one open key drawn three times the first gives 2 conditions and the second 3. Their solvers have the same rows in the same order for all decisions, keys and guards (`same-rows`), so either can stand at the blocks (`same-runs`). The conditions themselves are not equal, and `SameConditions` is refused.

**The work.** `Work.walked` and `Work.each-branch` count while they run, and their outcomes are proved to be the uncounted ones (`walked-is`, `each-is`). A look is one lookup of a split's key among the decisions. A price is one computation of CA18D's `need`.

| For all plans, fuel and decisions | Name |
| --- | --- |
| Looks of the walk ≤ looks of the branches | `looks-≤` |
| Looks of the walk ≤ number of splits in the plan | `looks-splits` |
| Prices of the walk ≤ prices of the branches | `prices-≤` |
| Calls of the solver are equal | `solves-≡` |

The last one takes the branches at their best. It assumes that a price above the fuel keeps the solver from being called, and the compiled `from-store` does behave so.

## 3. Counts in the compiled program

These are GHC's coverage counters (`-fhpc`) on the generated Haskell. The script stops if they differ from what `Work` says, or if `Work` differs from an account in Python that shares no code with it. Each cell is one walk / the branches.

| Plan | Fuel | Looks | Prices | Solver calls | Calls that make the plan |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full tree, 256 blocks | 9 | 255 / 2,048 | 256 / 256 | 256 / 256 | 511 / 511 |
| | 4 | 31 / 2,048 | 0 / 256 | 0 / 0 | 31 / 511 |
| | 0 | 1 / 2,048 | 0 / 256 | 0 / 0 | 1 / 511 |
| Stem of 100 splits | 101 | 100 / 5,150 | 101 / 101 | 101 / 101 | 101 / 101 |
| | 10 | 11 / 5,150 | 10 / 101 | 10 / 10 | 11 / 101 |
| The stem, first bit decided against the rest | 101 | 1 / 101 | 1 / 1 | 1 / 1 | 1 / 101 |
| A short side, and 256 blocks on the side that is skipped | 0 | 1 / 257 | 1 / 1 | 1 / 1 | 0 / 511 |

**Making and running are apart.** `Plans` builds a plan from a depth and a key and knows neither fuel nor decisions. The compiled plan is made as it is read, and the last column counts that. A plan that already stands in memory saves only the looks and prices.

**Plans of 2^60 blocks** take 1 look without fuel, 31 looks with fuel for 4 bits, and 1 look where the large side is skipped. `from-store` was stopped after 20 seconds on each of the three.

No time was measured, so there is no claim about speed.

## 4. Controls

**Closed cases by `refl`** in `Controls`:

- **No fuel and two open branches** (`no-fuel`). The walk gives one cut with one look. In CA19B's list two branches stop.
- **The early answer** (`early`). One side is the answer 7, and the other draws one more bit. With one unit of fuel the outcome is 7 and a cut. This is the smallest case that separates the walk from a check in advance: asking first for the greatest price on any way (2) gives no answer at all, and `early-lost` refutes that rule.
- **A side with 2^200 blocks**, skipped by a decision or out of reach of the fuel (`skipped`, `unpaid-split`, `one-paid`). Agda checks these at once, so its own evaluation doesn't go there either.
- **Wrong walks.** Not carrying the split's decision to the block (`not-forgetting`) and not charging for a split (`not-free`) are refuted.

**Six refused files**, each with an accepted twin: `DepthCheck`, `ForgottenDecision`, `FreeSplit`, `StopPerBranch`, `UnpaidSolve`, `SameConditions`.

**The compiled program** agreed with the account on 2,164 requests, 10 of them with results written by hand. Two faults were put into it. The depth check gave a wrong answer. Going branch by branch gives the right answers, and only the counters noticed it.

## 5. Limits

- **Looks, prices and calls are counted, and not what happens inside them.** A look goes through the list of decisions, which grows with the depth. A price and a solver call depend on the block.
- **`Work` is proved about its own counting run.** That the compiled code does as much is seen on the listed cases only.
- **No sharing between blocks.** Two equal blocks under different decisions are solved twice.
- **All answers are produced.** There is no early stop, and the two sides are joined as the runtime does it.
- **The plans are written by hand.** `shared-any` covers any finite tree, but a tree turned into a plan that way has only blocks without draws, so the solver has nothing to do there. No generated program was tried.

## 6. Recommendation

1. **Run plans with `shared`,** and keep `from-store` and `branches` as the specification. `Words` and `Table` of CA19B still speak about branches, and `shared-exact` carries their results over.
2. **Don't add a depth check in front.** The cut belongs at the split that can't be paid for.
3. **Keep one interface for the solver.** `Listed` is all that the walk needs, so the choice between CA19A's and CA19B's conditions can be made by cost alone.

## 7. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca20b/run.py'` compares and counts in a minute and a half. With `fault` it runs the two wrong programs. The results are in `agda/ca20b/recorded/`.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca20b/roots.txt)`. Inventory: `agda/caf3/inventory/CA20B.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54 agda/scripts/check.sh`. All eight parts and the audit of the five roots passed on this baseline.
