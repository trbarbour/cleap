# Report: step CA15D (an answer that still has open unknowns)

25 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CLP.md`](../TASK-AGDA-CLP.md), CA15D · Trace [`doc/trace/CA15D.md`](../trace/CA15D.md) · Base `f0a3889` · Sources [`agda/clients/CA15D/`](../../agda/clients/CA15D), [`agda/test/refused/CA15D/`](../../agda/test/refused/CA15D)

## 1. Answer

**Yes. A program can return an answer whose unknowns are still open, and its caller can narrow it, go on from it and narrow it again before anything is listed.** An answer has three parts: the visible bits, written over private unknowns, the number of those unknowns, and a CA13H store that says what is known of them.

- **Narrowing is exactly a conjunction.** Narrowing the answer by a constraint gives the instances that satisfy it. A refusal means that no instance does.
- **Nothing is lost or invented on the way.** Run, narrow, go on with new private unknowns, narrow again, and read out once at the end. The list is that of total rows sifted at each step: the same rows, order and multiplicity (`whole`).
- **An answer is never empty.** So `nothing` is the only way to say that there is none, and it always means that.

The smallest example returns `(u , u)` with one open bit. The caller says that the second component is true, and the first is then certainly true (`recovers`). With two independent bits the first stays open (`no-recovery`).

All of it is in the verified core and holds for every program, constraint and number of unknowns. The fragment is CA13H's: conjunctions of bindings, equalities and disequalities between Booleans. Nothing was compiled or timed.

## 2. Specification and representation

[`Rows`](../../agda/clients/CA15D/Rows.agda) was written first and has no store. A `Program` is a number of unknowns, a problem and a row of forms. `rows` reads that row at each solution that CA13H's enumerator `brute` finds. `Next` is a program that is given bits, `rows-then` composes the two, and `only` keeps the rows that satisfy a constraint.

| Item of the brief | Here |
| --- | --- |
| Visible variables | The `k` components. A caller's constraint is an atom over them, so it can't mention anything else |
| Private context | `private′`, a number. Unknowns are positions, the newest first |
| Witness | A valuation of the private unknowns. **One** serves all components (`Instance`) |
| Order, multiplicity | One row for each solution, `false` before `true`, the oldest unknown first |
| Fuel | The number of constraints told in one call of `narrow` |

[`Answer`](../../agda/clients/CA15D/Answer.agda) has the operations. None of them lists a row.

| Operation | What it does |
| --- | --- |
| `run` | Solves the program's problem once |
| `refine c` | Puts the visible forms in the place of the components in `c`, and makes one update of the store |
| `andThen` | Tells the old store what the continuation knows of the bits given, and puts its new unknowns on top |
| `view`, `drop` | Computes with or drops components; removes a private unknown that isn't needed |
| `sure`, `one` | Whether something is certain of the visible bits; one selected instance |
| `narrow`, `resume` | Narrows by a list of constraints within a budget, and goes on |

**States that can't be written:** a contradictory answer, a store with a cycle, a component read with another valuation than its neighbour, and a continuation that names the giver's private unknown (`GiversUnknown` is refused, since that type of names is empty).

**States that can be written and are unwanted:** an answer with private unknowns that nothing visible needs. `drop` removes only the newest one, so an unneeded one below a needed one stays.

## 3. What is proved

[`Exact`](../../agda/clients/CA15D/Exact.agda) speaks of which visible rows are possible, [`Listed`](../../agda/clients/CA15D/Listed.agda) of the list.

| Statement | Name |
| --- | --- |
| The instances of a narrowed answer are those of the old one that satisfy the constraint | `refined` |
| Narrowing is refused exactly if no instance satisfies the constraint | `refused` |
| `sure c` is true exactly if every instance satisfies `c` | `certain` |
| Every answer has an instance, and `one` is one | `occupied` |
| Going on gives exactly the rows to which some instance of the first answer leads | `composed` |
| A view has the images of the instances; dropping a private unknown changes no instance | `viewed`, `dropped` |
| A stopped run's answer and the constraints it still owes have together the instances asked for | `narrowed` |
| Stopping and going on is the same as a larger budget at once, as an equality of results | `resumed` |

| Against the independent rows | Name |
| --- | --- |
| Reading out what `run` returns gives `rows`, and `nothing` gives the empty list | `run-lists` |
| Narrowing and then reading out is reading out and then sifting | `refine-lists` |
| The same for going on, and for a view | `then-lists`, `prepare-lists`, `view-lists` |
| All steps in a row, with contradictions anywhere | `whole` |
| Dropping an unknown keeps each row's occurrences if it was defined, and halves them if it was open and unseen | `dropped-lists` |

Narrowing twice is `refined` or `refine-lists` used twice. Independence has a limit: both sides read a form by the same function `val`. The enumerator doesn't use the store.

## 4. Controls

Closed cases with results written by hand ([`Controls`](../../agda/clients/CA15D/Controls.agda)).

| Case | Name |
| --- | --- |
| Two constraints that only together contradict a third one | `narrowed-twice` |
| One bit shared on purpose (2 rows), and one new bit beside it (4 rows) | `shared`, `added` |
| A continuation that settles the bit it is given, or contradicts it | `tells-back` |
| One pair with two completions, before and after the unknown is dropped | `two-completions`, `forgotten` |
| A defined unknown goes; a seen one stays | `kept` |
| Two stopped runs with equal answers so far and opposite outcomes | `stopped`, `resumed-both` |
| 60 open bits returned, narrowed twice, and three queries | `many-narrowed` |

The last case has 2⁶⁰ rows, and Agda decides it by reduction. That shows that no rows are listed. It is no measurement.

| Wrong way | What goes wrong | Where it doesn't show |
| --- | --- | --- |
| New unknowns taken by name (`by-name`) | The new bit becomes the answer's own: 2 rows for 4, and "both are equal" is certain | If the answer has no private unknown (`capture-unseen`) |
| Hiding an unknown that is still seen (`hidden-early`) | The components no longer agree | In each component alone (`each-alone`) |
| The selected witness used as the answer (`witness`) | It refuses "the second is true", which the answer allows, and is certain that the first is false | If only one row is possible |

Seven refused files, each with an accepted twin: `GiversUnknown`, `IndependentBits`, `CapturedName`, `HiddenTooEarly`, `SelectedWitness`, `StoppedIsNoVerdict`, `DroppedCompletion`.

## 5. What a bag collector would need besides

**What is forgotten when an unknown goes is only how many completions stand behind a row.** The possible rows stay the same. So a caller that asks what is possible, certain or contradictory can drop it, and a caller that counts can't. `dropped-lists` gives the missing piece of information: a factor of two for each open unknown that was dropped.

**That factor counts completions, not derivations.** In `not-derivations` a search ends twice with the same closed answer, and one single derivation returns an answer with an unseen open bit. Both read out as the same two rows. So a collector needs three things that an answer doesn't have:

1. An occurrence label for each derivation, beside the answer and not in it.
2. A rule for whether completions of private unknowns count at all, and the factor if they do.
3. A rule for one visible row that several completions give, since narrowing and dropping treat them alike.

None of these was built. Answers here come from one derivation, and there is no search in this step.

## 6. Limits

- **Disjunction** is outside. An answer that needs one must be several answers.
- Constraints on an answer speak of its components directly. A constraint on a combination needs a new component, and `view` makes only copies, negations and constants.
- `drop` looks only at the newest unknown.
- An answer isn't in a normal form: two answers with the same instances can differ. No equality test was made.
- Cost isn't studied.

**For the shared code:** nothing is proposed. If a client needs open answers, the parts to take over are `refine` and `andThen` with `refined` and `composed`. That is Tim's decision.

## 7. Checks

Work began at the brief's fixed base `202c918`. Before the first commit it was moved to main at `f0a3889`, so that the live audit gate covers it. No file of CA15B, C or E was read or imported.

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=f0a3889 agda/scripts/check.sh` | Passed, all parts, in 25 minutes. The seven refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca15d/roots.txt)` | Passed. The five modules reach only the core's builtins: lists, `Maybe`, booleans, equality, natural numbers, pairs, the unit type and `Agda.Primitive` |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3, for all cases. **Tested:** the closed cases in section 4, by reduction inside Agda. **Conjectured:** nothing.

