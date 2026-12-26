# Step CA21F: when the two orders of the table are literally the same (26 December)

Source: `doc/TASK-AGDA-CA21.md`, CA21F; the review of #708, on the converse to the order condition. Report `doc/reports/REPORT-CA21F.md`. Base `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`. New files only, under `agda/clients/CA21F/`, `agda/test/refused/CA21F/` and `agda/ca21f/`, and the step's own `agda/caf3/inventory/CA21F.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from another CA21 study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A fuel-bounded version of `Ordered`, for the paid splits only | `Paid.Paid` | Its clause for no fuel is `⊤`; `three-said`, `never-opened` |
| Decidable | `Paid.paid?`, `Exact.literal?` | `Controls.in-order` computes; `wide-said` |
| Sufficiency for the full lists | `Exact.sufficient` | Accepted for all trees, fuels, requests and decisions |
| Necessity under coverage | `Exact.necessary`, without coverage | The same; `uncovered`, `not-covered` |
| The review's first inversion | `Exact.inversion` | `three-listed`, `LaterFuel` |
| The condition for all fuels and `Ordered` | `ordered-paid`, `paid-ordered`, `always-ordered`, `once-ordered` | Accepted; `not-ordered-needed` for one fuel |
| Zero fuel | The clause above | `three-said`, `preset` |
| A skipped earlier key | `first-open` | `skipped`, `mended` |
| Presets | `decided i δ` first | `preset`, `mended` |
| Repeated keys | No condition on the request | `repeated` |
| Failures | Failed ends have rows | `failures` |
| A branch that never opens | Only the branch taken is looked at | `never-opened`, for every tree there |
| Successes hide the inversion | `not-winners` | `rows-hidden`, `HiddenByFailure` |
| Values hide it, separately | `not-values` | `values-hidden`; `values-differ` is the neighbour that shows it |

## Audit of the roots

`CA21F.Paid`, `CA21F.Exact` and `CA21F.Controls`, each at `clients/CA21F/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. Beside each other they reach `Kics.Base`, `Kics.Bag`, `Kics.Runtime`, modules of CA14C, CA18D, CA19B and CA20C and what those import. Nothing is excluded. The files under `test/refused/CA21F/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**No coverage in the theorem.** The proof by CA20C's `permutation` needs `Covers` for the whole tree, which asks for splits that no fuel has paid. `sound` and `reached` are weaker than a permutation, hold for every request, and are enough.

**Rows at the cut, not lengths.** Comparing the lengths of the two halves needs `need` for each side. Rows on the two sides differ at the key itself, so the list has one cut only (`one-cut`).

**`halves` comes from CA20C's `literal`** for one draw above two failures. The lemma it needs is private there, and copying it would be a second proof of the same fact.

**The decision tests the key before the branches.** A wrong split ends it.

## Left open

A condition for the order of the successful rows alone.
