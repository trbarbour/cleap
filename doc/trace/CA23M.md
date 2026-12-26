# Step CA23M: an order-sensitive alternative for the fee query (26 December)

Source: `doc/TASK-AGDA-CA23.md`, CA23M (PR 813), and Tim's request of 26 December, 09:34 UTC. Starting commit `ebae456899639f7dd39a180768dd92b1036548c9`. Report `doc/reports/REPORT-CA23M.md`. New files only, under `agda/clients/CA23M/`, `agda/test/refused/CA23M/` and `agda/ca23m/`, with their lines in `agda/caf3/inventory/CA23M.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA21O's source and arithmetic results, CA20M's search | `Right`, which imports `CA21O.Source`, `Closed`, `Exact` and `CA20M.Client` | Agda |
| A direct enumerator in the generated order | `Direct.payments` | `Order.in-order`, for all inputs |
| List equality, multiplicity and status for complete fuel | `Right.complete-list`, `one-place`, `direct-right` | The same |
| Below the price: fallback, or a separate theorem | The theorem: `in-order` and `direct-right` have no condition on the fuel | The same |
| Empty, one and many payments | `Controls.none`, `one-only`, `many`, `few-ones`, `large` | `refl`, compiled comparison |
| Direct and pruned clients compared, with first demand | `Right.pruned-same`; `COUNTED`, `TIMED` in `run.py` | `recorded.txt`, `raw.csv`, `memory.txt` |
| The search without pruning, as CA22P advises | `Client.searched`, `Right.searched-same` | The same |
| The ones-first order fails | `Controls.ones-first-wrong`; refused `OnesFirst` | Agda; Agda's error |
| The fee-free equation fails | `Controls.fee-free-wrong`; refused `FeeFree` | The same |
| Membership kept apart from the order | `Right.pays`, `all-paid` against `Order.in-order`; `Controls.same-members` | Agda |
| Apart from CA22P's composition | Nothing of CA22P or CA21M is imported | The imports |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA23M/{Direct,Order,Client,Right,Controls}` | Verified core | None |
| `clients/CA23M/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca23m/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA23M/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**One list for every fuel, and no fallback.** A test for the price with the search behind it would have met the brief. But the price of a payment never rises while the number of twos falls, so the affordable payments are the end of the complete list. That needs one lemma (`still-paid`) and removes a second engine.

**The proof goes through a list of tests.** `chosen` looks at every number of twos and keeps a payment if it has few enough ones and is paid for. The formula of CA21O is brought to it from one side, the enumerator from the other.

**The start is a bound with tries behind it,** and not an exact formula. An exact one has to distinguish whether either number is 0. The tries do that, and the proof needs only that nothing above the bound is affordable.

**The plain search is written again here,** since CA21M's, which does the same, isn't on the base.

## Left open

A bound for the number of tries, observed as three at most. The same construction for a class of linear guards.
