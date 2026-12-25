# Report: step CA19D (alternatives with hidden local bits)

25 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA19.md`](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-CA19.md), CA19D · Trace [`doc/trace/CA19D.md`](../trace/CA19D.md) · Base `c353322` · Sources [`agda/clients/CA19D/`](../../agda/clients/CA19D), [`agda/test/refused/CA19D/`](../../agda/test/refused/CA19D)

## 1. Answer

**Yes. Alternatives with different numbers of local bits can share a visible context, and their local bits can be hidden.** The caller's conditions can come before the hiding or after it, and the answers are equal, not only their rows (`hide-restrict`, `hidden-narrow`). Before the hiding, each visible bit is renamed past the local ones (`skip`).

**After hiding, the unknowns behind the local bits can always be removed.** What is left is the old answer, told what the alternative needs of the visible bits. It has no more unknowns than before (`removal`, `as-before`). Conditions can come after this too (`removal-restrict`).

**Multiplicity changes at one place only, and by one factor for each alternative.** Hiding keeps every row as often as it was. Removing the unknowns divides by 2^o, where o is the number of local bits that the solved alternative leaves open. All visible rows of the alternative have the same o, and conditions of the caller don't change it (`uniform`, `hidden-lists`, `factor-stays`). Existence never changes.

All of it is in the verified core. Nothing was compiled or timed.

## 2. The parts

| Module | Content |
| --- | --- |
| `Spec` | Alternatives, the renaming, and all completions as total rows. No store |
| `Hide` | The part that runs: `extended`, `hide`, `drops`, and the account of a search. No proof |
| `Commute` | Hiding and conditions commute; the unknowns go |
| `Counts` | Completions, multiplicity and existence for one alternative |
| `Whole` | The same for a whole search |
| `Apart` | Both alternatives in one store |
| `Controls` | Closed cases, and wrong ways |

An alternative (`Branch j`) has a number of local bits and conditions on them and on the j visible ones. `extended` puts it on top of an answer by CA15D's `prepare` and `andThen`. Hiding is CA15D's `view`, and removing is CA15D's `drop`, once for each local bit. In the whole search each success of CA18C brings its own alternative. So the two alternatives of the brief are a special case of any number of them.

## 3. What is proved

For every answer, every alternative and every list of conditions:

| Statement | Name |
| --- | --- |
| **Narrowing by renamed conditions and then hiding is hiding and then narrowing**, as an equation between answers | `hide-restrict` |
| Hidden and removed, an alternative is the old answer with the alternative's visible part told to it (`told`) | `removal`, `as-before` |
| Conditions before the hiding, or after the removal: equal | `removal-restrict` |
| An alternative lists the completions of the specification | `extended-lists` |
| Hiding forgets the local bits of each row, and no row | `hide-lists` |
| **Each row of the removed answer is listed 2^o times by the hidden one**, also after conditions | `hidden-lists`, `factor-stays`, `count-copies` |
| Said by total rows alone: a visible row has no completion, or exactly 2^o, with one o for all rows | `uniform` |
| A visible row is there exactly if the answer had it and some local bits fit | `hidden-means`, `told-means` |

For every search, every fuel and every list of conditions of the caller:

| Statement | Name |
| --- | --- |
| Hiding and removing commute with narrowing, entry by entry, also for contradictions, failures and stopped paths | `hidden-narrow`, `removed-narrow` |
| **Narrow and then read out equals expand and then filter**, with tags, numbers of local bits, order and multiplicity | `whole` |
| The rows after hiding, and after removing | `hidden-rows`, `removed-rows` |

For two alternatives at once: the joint answer, hidden, has exactly the visible rows that fit both (`both-fit`), if the second alternative's names are kept apart from the first one's (`apart`).

## 4. Where multiplicity changes

| Step | Existence | Tagged completions | Visible rows |
| --- | --- | --- | --- |
| A condition of the caller | Narrowed | Filtered | Filtered; the factor 2^o stays |
| Hiding the local bits | Same | One row for each completion, without its local part | Same multiplicity |
| Removing a local bit that the alternative defines | Same | Same number | Same multiplicity |
| Removing one that it leaves open | Same | Halved | Each row half as often |
| Forgetting the tag | Same | Two derivations can't be told apart | Same number of rows |

So an answer without the unknowns is enough for a client that asks which rows exist. One that counts completions needs o besides, one number for each alternative. One that counts derivations needs the tags, and no removal can disturb them.

## 5. Controls

| Case | Name |
| --- | --- |
| **No local bit against two free ones.** 2 derivations, 10 completions, 10 rows when hidden, 4 when removed, 2 different ones. With x true: 2, 5, 5, 2, 1 | `zero-two-counts`, `five`, `five-filtered` |
| Both orders of condition and hiding | `either-order` |
| A local bit equal to a visible one, alone and beside a free one | `factors`, `follows-counts` |
| What was said through a hidden bit is still known | `still-known` |
| A contradictory alternative keeps its tag and leaves its sibling alone; one that only the condition contradicts | `contradictory` |
| A path that is stopped before its alternative | `stopped-early` |

| Wrong way | What goes wrong |
| --- | --- |
| **One name for the local bits of both alternatives** | One alternative sets its bit equal to x, the other one sets its own opposite to x. A client that asks for both has eight visible rows. The mutant has none (`both-at-once`, `Aliased` refused) |
| The same mistake where both alternatives say the same | Existence doesn't show it. There are 16 pairs and not 8 (`same-rows-more-pairs`) |
| A condition that mentions a hidden bit | It is no variable of the caller (`HiddenBit` refused, `hidden-name`). It would hold for one of two completions that look the same outside (`no-meaning`) |
| A visible name used inside without the renaming | The condition falls on a local bit and x stays open (`unmoved`, `NotMoved` refused) |
| A local bit of the other alternative | `OtherBranch` refused |
| Rows without tags | Two derivations look like two completions of one (`one-or-two`) |
| Removing taken for hiding | 8 rows and not 16 (`SameCount` refused) |

Five refused files, each with an accepted twin.

The alternatives of the alias control are the smallest separating case that I know of: one local bit and one condition on each side. Each alternative is harmless alone. The mistake shows only to a client that holds both at once, and that is why the control has one.

## 6. Limits

- CA13H's conditions only: a bit, equal, or different. The factor 2^o depends on this. With a disjunction in an alternative, the visible rows could have different numbers of completions.
- A visible result can depend on a local bit only through a condition. It isn't returned directly.
- Local bits belong to a success. A choice inside the search still reads one of the common bits.
- The step isn't tied to the runtime's search. CA19C does this for a common context.
- `both-fit` is about existence. The number of pairs is only shown for closed cases.
- A stopped path keeps the conditions that it owes. That it can go on later without loss is proved in CA18C, and wasn't repeated here.

**For the shared code:** nothing is proposed. If CA18C's entries get local unknowns, I'd keep the removed answer and o in each entry. This keeps what existence, completions and derivations need, and no hidden unknown stays in the store.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=c353322ba229bb862f5ac0eda121e833d5f614bd agda/scripts/check.sh` | Passed, all eight parts, in 38 minutes. The five refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca19d/roots.txt)` | Passed. The seven modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 5, by reduction inside Agda. **Measured:** nothing.
