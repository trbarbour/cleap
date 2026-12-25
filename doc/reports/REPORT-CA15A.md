# Report: step CA15A (solving with the store gives the search's paths)

25 December 2026 · Claude for Timothy Barbour · Brief [CA15A](../TASK-AGDA-CLP.md#ca15a) · Review [through #621](../REVIEW-AGDA-THROUGH-621.md) · Trace [`doc/trace/CA15A.md`](../trace/CA15A.md) · Base `e246aad5` · Sources [`agda/clients/CA15A/`](../../agda/clients/CA15A), [`agda/test/refused/CA15A/`](../../agda/test/refused/CA15A)

## 1. Answer

**Solving with CA13H's store and reading it out gives the rows of CA14C's successful paths, one to one.** This is proved in the verified core for every number of bits and every condition of CA14C's language.

**The order agrees too, so no permutation is needed.** The first bit drawn becomes the store's oldest unknown. Read out, the store then gives the search's own list: values, repetitions and order.

**A client may use the solver in place of the search if all of this holds:**

1. It draws a fixed row of bits first, tests afterwards, and returns a function of the row.
2. Its keys are distinct, and none was decided before.
3. It applies the function to every row that the solver gives, and removes no repeated value.
4. It wants the answers from a search with fuel for every draw. If it also wants the outcome at a smaller fuel, it compares the fuel with the number of bits itself.

Points 2 and 4 are exact conditions and not only sufficient ones (§4).

## 2. From conditions to the store

CA14C's rows have the first bit in front. CA13H's valuations have the newest unknown at the end. `Translate` turns one into the other by two inverse maps, `row` and `aged`, and reverses the unknowns in the same way (`age`).

**A valuation satisfies the translated problem exactly when its row satisfies the condition** (`same-meaning`, in both directions).

**A condition on two constants can't be told to the store.** Each of CA13H's constraints speaks of an unknown. So the translation decides such a condition itself, and gives no problem if it is false. With no unknowns there would be no other way: every problem on zero unknowns has a solution (`always-solved`).

## 3. What is proved

`by-store` translates, solves, reads out and turns the valuations into rows. It draws nothing and has no fuel.

| Statement | Name |
| --- | --- |
| The solver's list is CA14C's list of models | `Solve.in-order` |
| So it has each satisfying row at one position, and no other row | `rows-exact` |
| **A path that returns a row is the same as a proof that the store admits its valuation** | `path≅member` |
| **It is also the same as a position in the solver's list** | `path≅position`, `paths≅positions` |
| The paths of a visible result are the solver's rows above it | `Client.fibre`, `fibre-listed` |
| The copies of a visible part are counted over the hidden bits | `visible-copies` |
| The outcome at every fuel, if the client compares the fuel | `at-every-fuel` |

The two inverse maps are the two directions of `path≅member`. One reads the row that a path returns, and the proof that it satisfies the condition. The other goes from the store's valuation back to the draws. `Controls.and-back` follows one path both ways.

The proof composes CA13H's `same-list` with CA14C's `InOrder`, `row-paths` and `same-at-every-fuel`, as they landed. What is new is the translation, and that the two listings have one order (`same-rows`).

## 4. Exactly which clients

These hold for programs that draw all bits first, test afterwards and return a function of the row.

| Question | Exact condition | Name |
| --- | --- | --- |
| For which keys does the solver give the paths' rows, for every condition? | The keys are distinct, and none was decided | `keys-exactly` |
| At which fuels `f` is the outcome the solver's list, exhausted? | `n ≤ f` | `outcome-exactly` |
| At which fuels are the answers the solver's list, status aside? | `n ≤ f`, or the solver finds nothing | `answers-exactly` |

**`keys-exactly` is about all conditions together.** With a repeated key, one particular condition can still agree by chance. The condition that is always true already tells the difference.

**These clients may not use it:**

- **One that needs the status and doesn't compare the fuel.** The solver refutes `x = y, x ≠ y` at once. The search is cut at fuel 1 and exhausted at fuel 2 (`one-below`), so agreement with enough fuel doesn't carry over to every fuel (`no-transfer`).
- **One that tests between its draws, if it wants the status.** An early failure can make less fuel enough (`early-client`).
- **One that hides a bit in the store before reading out, or removes repeated values, if it counts.** Both lose copies (`lost`, `agree-once`).
- **One that goes on drawing after the test,** or draws different bits on different branches. No theorem here covers them.

## 5. Bits numbered in another order

The solver never sees the keys, so distinct keys may come in any order (`any-keys`). The bits are another matter. A client may want to number them in another order than they are drawn, and then it must supply the matching of the two orders.

**With such a matching the occurrences are the same, and the list in general isn't.** `Reorder.permutation` gives the correspondence of positions explicitly, and `same-occurrences` carries it to any function of the row. In the example with two bits the second and third rows change places (`other-list`, `moved`).

## 6. The cases of the brief

| Case | Result | Name |
| --- | --- | --- |
| No variables | One row for a true condition and none for a false one | `none-solved` |
| An unsatisfiable condition | No store. The search is cut at fuel 1 | `refuted`, `one-below` |
| One open hidden bit | The visible value comes twice. Hidden in the store first, it comes once | `kept`, `lost` |
| Reordered keys | The same outcome | `any-keys` |
| Two rows with one visible value | It is listed twice. Without repetitions, once | `agree-twice`, `agree-once` |
| Fuel one below the draws, with models | No answer, where the solver has two | `answers-differ` |
| A repeated key, a decided key | The solver doesn't stand in | `not-repeated`, `not-decided` |

Five refused files each have an accepted twin before the refused line: `YoungestFirst`, `HiddenBeforeReading`, `ShortFuel`, `RepeatedKey`, `OtherOrder`.

Three faults were put into the translation on a copy: a disequality with a constant read as an equality, a false constant dropped, and the first bit made the newest unknown. Agda refused each at the lemma concerned.

## 7. Trust and limits

| Root | Class | Our modules reached, itself included |
| --- | --- | --- |
| `Translate` | verified core | 11 |
| `Solve` | verified core | 15 |
| `Client` | verified core | 16 |
| `Reorder` | verified core | 16 |
| `Controls` | verified core | 20 |

- `agda/caf2/run.sh roots` gave its verdict, compatible core, for the five together. They reach the eight builtin modules that the trace lists, and not `Agda.Builtin.Strict`. There is no postulate and no executable support.
- **Machine-checked:** all statements named here. **Measured:** nothing. Nothing here says that the solver is faster. Its list has 2ᵏ rows for k open unknowns.
- **Conjunctions of equalities and disequalities between bits.** CA13H proves that its store can't hold a disjunction.
- **The answers and the status are compared.** Which keys were read, how often, and what the search costs are not.
- **CA15C's laws alone wouldn't be enough.** They speak of membership and possibility. This step needs each row once, and the order.

## 8. Reproducing this

- Modules and refusals: `agda/scripts/check.sh modules studies1 studies2`, or the whole check without arguments.
- The audit: `agda/caf2/run.sh roots` with `clients/CA15A/` before each of `Translate.agda`, `Solve.agda`, `Client.agda`, `Reorder.agda` and `Controls.agda`. The inventory lines are in `agda/caf3/inventory/CA15A.tsv`.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
- The smallest witnesses: `Controls.unequal-solved` and, for the status, `one-below`.

## 9. Recommendation

1. **Accept the solver for the clients of §1**, as a proved replacement in the model. No production search uses it.
2. **Project last.** Give the client the full rows, and let it apply its function.
3. **Keep "no solution" and the search's status apart.** The solver knows the first only.
4. **Keep the oldest unknown for the first draw.** Any other numbering costs the order.

The next question is a client that can't be put into this form: one whose later draws depend on earlier tests. No decision of Tim's is needed for this step to land.
