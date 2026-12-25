# Report: step CA19E (counting completions without listing them)

25 December 2026 · Claude for Timothy Barbour · Brief [CA19E](../TASK-AGDA-CA19.md#ca19e) · Review [through #652](../REVIEW-AGDA-THROUGH-652.md) · Trace [`doc/trace/CA19E.md`](../trace/CA19E.md) · Base `c353322` · Sources [`agda/clients/CA19E/`](../../agda/clients/CA19E), [`agda/test/refused/CA19E/`](../../agda/test/refused/CA19E)

## 1. Answer

**Yes. The number of tagged completions is a sum over the alternatives of a power of two each, and it equals the length of the list that is really read out after narrowing.** It holds for every program of CA18C, every fuel and every list of conditions (`delivered-size`), and also against the specification that expands everything first and then filters (`specified-size`).

**The factor 2 for an open bit is CA18H's law, and so is the factor 1 for a forced one** (`Factor.weight-counts`). A forced bit keeps the number because its definition allows exactly one value above every parent. Where the numbers above the parents differ, there is a sum and no product.

**For a test that no store can hold, such as `x or y`, only the open bits that the caller sees are enumerated** (`tested-size`). The hidden ones are still a factor.

Everything is in the verified core. No axiom, no choice, no change to earlier modules.

## 2. The class, and three observers

The class is CA18C's successes after any refinement. The store of such an answer has free bits, and bits forced to a constant or to an older bit, perhaps negated.

| Observer | What it says | Is computed from | What is enumerated |
| --- | --- | --- | --- |
| `derivations` | Successes that are left | The account | The paths of the search |
| `all-completions` | Tagged completions: one for each success and whole row | One step for each bit of each store | The paths |
| `results` | Different visible results | `groups`, then repetitions between alternatives are removed | The paths, and for each the open bits that are seen |

`groups` gives, for one success, each visible result with the number of completions behind it. An open bit that nothing visible mentions doubles the number. One that is mentioned is a choice between its two values.

## 3. What is proved

| Statement | Name |
| --- | --- |
| A store has `weight` members, by CA18H's `fresh-count` and `told-factor` | `weight-counts`, `listed-weight` |
| For any account, also one resumed or narrowed twice, the sum of the weights is the length of the readout | `account-size` |
| **The same for a whole narrowed search, and for expanding first** | `delivered-size`, `specified-size` |
| **For every Boolean test of the visible result, the weights of the passing groups add up to the number of completions that pass** | `groups-worth`, `tested-size` |
| The groups show exactly the results that the completions show | `shown-instance`, `seen-members` |
| One success has one group for each of its results | `shown-once` |
| The number of different results is that of the readout | `results-size` |

By `shown-once`, a list of the different results of one success can't be shorter than its groups. A test that only needs a number might do with less work.

## 4. Which lists are avoided, and which remain

| List | Length | Status |
| --- | --- | --- |
| Rows of a store (`listed`), and the readout of an answer | 2 to the number of open bits | Avoided. Only `Factor` and `Readout`, the proofs, mention them |
| All completions before a filter (`expanded`) | The sum of these | Avoided |
| Successes, failures and stopped paths | At most 2 to the fuel | **Remains.** The sum runs over them |
| Results seen, for `tested` and `results` | 2 to the number of open bits that are seen, for each success | **Remains** |
| Comparing results between alternatives | Pairs of results seen | **Remains**, only for `results` |

`wide-numbers` shows the difference. With 64 common bits, one of them visible, Agda computes 2⁶⁴ completions before the condition and 2⁶³ after it while it checks the file. `wide-tested` does the same for `x or y`: three quarters of 2⁶⁴.

CA13H has a number for a store too, `models`. It writes the double as a sum of two equal calls. `weight` calls itself once for each bit. The two are equal by `one-number`. I timed neither.

## 5. The example 2, 4, 1

Two alternatives show `x`, and nobody reads `y` (CA18C's `both-x`).

| | Derivations | Completions | Results |
| --- | --- | --- | --- |
| Before | 2 | 8 | 2 |
| After "the visible bit is `true`" | 2 | 4 | 1 |

`two-eight-two` and `two-four-one` compute them with the three observers. `both-listed` gets the last two columns from the lists.

## 6. Controls

| Case | Numbers | Name |
| --- | --- | --- |
| No children: a contradiction, a failure, a stopped path | 0, 0, 0; with one more unit of fuel the stopped path has one completion | `no-children`, `later` |
| A shared bit: both visible bits are `x` | 8 completions, two results and not four; asked to differ, none | `shared`, `shared-tells` |
| Free and forced bits: `x` equal to `y`, the label free | 8, then 4 | `forced` |
| **Unequal numbers above the parents**: the first alternative forces `y`, the second leaves it free | 1 + 2 = 3 | `one-and-two` |
| The test `x or y` on two open bits, a third one hidden | 6 of 8; above `x` false 2, above `x` true 4 | `by-groups`, `per-parent` |

`one-and-two` is the sum that CA18H found for a solver with a disjunction (`either-three`).

| Wrong count | It gives | Right | Refused |
| --- | --- | --- | --- |
| **Parents that pass, times the number of values** | 8 | 6 | `DomainSizeAfterTest` |
| Alternatives times the number of values | 4 | 3 | `EqualChildren` |
| A forced bit counted like a free one | 8 | 4 | `ForcedAsFree` |
| Results seen, without the hidden bits | 2 | 4 | `HiddenForgotten` |
| **One for each proof of `x or y`** | 8 | 6 | `ProofsCounted` |

Each refused file has an accepted twin. The smallest separating example is `one-and-two`: two alternatives and one bit.

**Tested by hand, not in CI.** Five faults were put into a copy of `Count`, and Agda refused `Factor` or `Readout` each time: a forced bit doubled, a free bit not doubled, a hidden bit not doubled in a group, one side of a split left out, and a contradiction counted as one.

## 7. Limits

- **The paths of the search are enumerated.** Alternatives that differ only in bits nobody asks for are not merged. CA18C shows why merging before the last condition is unsafe.
- **CA18C's class.** All alternatives share their bits. Private bits of one alternative are CA19D's subject.
- **A stopped path counts as 0.** The number is that of what is delivered at this fuel, so it is final only when no path is stopped.
- **The numbers are lengths.** For one store the rows are also proved different. Across a whole search I didn't prove that. CA18C's `one-tag` and `one-owner` point that way.
- Conditions in the account are CA13H's: values, equality and disequality. Other tests come after them, through `tested`.
- Nothing was compiled or timed.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the five refused files | Accepted, and refused with the messages they state |
| `agda/caf2/run.sh roots $(cat agda/ca19e/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base c353322ba229bb862f5ac0eda121e833d5f614bd` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs the eight parts on the PR |

**Proved:** section 3, for all cases. **Tested:** sections 4 to 6, by computation inside Agda. **Measured:** nothing.

## 9. Recommendation

1. **Count with `all-completions` where only atoms were told, and with `tested` for anything else.** Both take CA18C's account as it is.
2. **Keep the three observers apart.** No one of the numbers gives another.
3. **Change nothing shared.** If a client needs this in the library, take `Count`, which has no proof in it, and keep `Readout` as its evidence.

No decision of Tim's is needed for this step to land.
