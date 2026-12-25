# Report: step CA15C (which laws let a client change solvers)

25 December 2026 · Claude for Timothy Barbour · Brief [CA15C](../TASK-AGDA-CLP.md#ca15c) · Background [CA13H note](../NOTE-CA13H.md) · Trace [`doc/trace/CA15C.md`](../trace/CA15C.md) · Base `b1fc7375` · Sources [`agda/clients/CA15C/`](../../agda/clients/CA15C), [`agda/test/refused/CA15C/`](../../agda/test/refused/CA15C)

## 1. Answer

**Five operations and four laws are enough for a client that asks what is possible.** The operations start a store, tell it a constraint, open a private unknown, hide it, and check. The laws say which valuations are in the store after each of the first four. `check` needs no law of its own, because its result carries the evidence.

**Any two solvers with these laws give one answer wherever both decide.** If both are complete, they agree on every script and every question. Three solvers satisfy the laws:

| Solver | What it keeps | Complete |
| --- | --- | --- |
| `aged` | CA13H's store, where each unknown is open or defined by older ones | yes |
| `table` | A list of the valuations still possible | yes |
| `owing k` | What it was told, of which `check` works off at most `k` constraints | no |

**The laws don't fix everything that a client could look at.** They leave open which witness is found, how long a list is, and whether the solver decides at all. A client may not rely on these, unless it asks for the extra that promises them (§4).

All of this is private to the study, and proved in the compatible core.

## 2. The signature

`Signature` has two parts.

**`Space` is the meaning, and names no solver.** It has contexts, valuations, constraints and satisfaction. A context can get one more unknown. A valuation is extended by an element and restricted by forgetting it, and restricting an extension gives the old valuation back.

**`Domain` is a solver for a space.** `In` says which valuations a store admits. For every store σ, constraint c and valuations ρ and ω:

| Operation | Law |
| --- | --- |
| `start` | Every ρ is in it |
| `tell σ c` | ρ is in it exactly when ρ is in σ and satisfies c |
| `fresh σ` | ω is in it exactly when its restriction is in σ |
| `hide σ` | ρ is in it exactly when some ω in σ restricts to ρ |

`hide` is a joint projection. It keeps what the visible unknowns have to do with each other.

**`check` returns one of three results.** `confirmed` has a particular valuation and the proof that it is in the store. `refuted` has the proof that none is. `undecided` claims nothing, and the store still has every obligation, since the laws hold for it too. So a wrong claim can't be written, and no witness is ever made from mere existence.

**What follows for every solver:**

- A fresh unknown can be any element, whatever the store says (`any-element`).
- Opening an unknown and hiding it again changes nothing, if there is an element at all (`fresh-hide`).
- Hiding gives the strongest visible consequence (§5).

## 3. The client

A script tells constraints and opens private unknowns. What follows a private part can't mention its unknown, by its type. `Means` gives the meaning of a script on a valuation, without a solver.

| Statement | Name |
| --- | --- |
| Running a script adds exactly its meaning to the store | `run-law` |
| The answer `yes` means that a valuation satisfies script and question. `no` means that none does | `possible-right` |
| Two solvers that both decide give one answer | `agree` |
| Two complete solvers give one answer always | `same-answer`; for these two, `Controls.always` |

A question is itself a script. Asking whether two visible bits can be given values is the case with two bindings. The client returns `yes`, `no` or `unknown`, and doesn't show the witness.

## 4. What isn't in the minimum

| Extra | What it promises | Who has it | Why it is no consequence |
| --- | --- | --- | --- |
| `Complete` | `check` always decides | `aged`, `table` | `owing 2` has the laws and stops (`owing-incomplete`) |
| `Entailing` | It decides whether a constraint follows | `aged`, `table` | It is derived from `Complete` if every constraint has a complement (`entailing`) |
| `Listing` | All members, perhaps more than once | `aged`, `table` | |
| `Counting` | The number of members | `aged` | The length of a list isn't it (`length-is-no-count`) |

**Entailment comes in two ways.** `aged` uses the general construction: c follows from a store if telling its complement gives a contradiction. `table` looks at every row, which needs no complement and works for disjunctions too.

**Counting needs care after hiding.** The table starts with four rows for two bits. Hiding one leaves four rows with two different members. That obeys every law, and the length would count the hidden bit as well. `Counts` therefore asks for evidence: a list that has each member once, with this length. For `aged` the number itself is computed from the open entries alone.

**The evidence is needed.** A first version only said that every such list has this length. That is empty where no such list exists, so a solver with infinitely many members could have claimed zero. Codex found this in review. Now a store has one number at most (`one-number`), and zero means that it has no member (`zero-is-empty`), whatever the space.

**No extra promises an order or occurrences of a search.** CA14C's contract asks for each satisfying row at one position, and for the order if the whole outcome is wanted. `Listing` is weaker than both. A solver that is to meet that contract has to prove more than this signature says.

## 5. Hiding, and what stronger elimination needs

**The universal property is proved with explicit maps** (`hide-strongest`). Take any property Q of visible valuations. It holds of all members of the hidden store exactly when it holds of the restriction of every member of the original one. In one direction, a member is the witness for its own restriction. In the other, `hide-law` supplies the witness.

The converse holds too: whatever has this property is the projection (`strongest-above`). So the law for `hide` could be replaced by the property, and nothing would change.

**This covers the newest unknown only.** For `aged` nothing older is defined by it, so its entry can be dropped. Hiding an arbitrary unknown needs more. What follows is an argument and not a proof:

1. **A store that can say the result.** In y = x, z = x, hiding x must leave y = z. Dropping the entry of x would leave two definitions without a meaning, so one has to be rewritten as the other. For equalities and disequalities of Booleans this is always possible.
2. **A language closed under elimination.** With three elements it already fails. "Some x differs from a, b and c" says that a, b and c aren't all different. No conjunction of equalities, disequalities and bindings says that.
3. **A way to find the witness.** With finitely many elements one can try them. Otherwise the solver must compute one.
4. **A renaming of what is left**, with its own law, since the context loses an unknown from the middle.

## 6. The cases

Expected answers are written by hand in `Controls`, and hold by `refl`. Y and N stand for yes and no, and the order is FF, FT, TF, TT.

| Case | Answers | Name |
| --- | --- | --- |
| A private p with p = x and p = y, then hidden | Y N N Y, by both solvers | `tied-four` |
| The same with p = x and p ≠ y | N Y Y N, by both | `opposed-four` |
| One bit at a time, for either script | Always both possible, by both | `singles-same` |
| x = y against y = x | The same four answers | `reversed` |
| A contradiction in the private part | N N N N | `clash` |
| Two scripts with the same first two constraints, at budget 2 | Both `unknown`. The complete solvers say yes to one and no to the other | `both-stop`, `opposite-ends` |
| The same at budget 3 | yes, and no | `later-decided` |
| The witness of the empty script | FF by `aged`, TT by `table` | `other-witness` |

**The limit of the interface** is the relation with three models, `x or y`. It can be a constraint of a `Space`, and the table is a solver for it, with three rows (`three`). CA13H's store isn't: `no-aged-or` proves that no function whatever on these stores obeys the law for `tell`. So the signature is wide enough for disjunction, and the choice of representation decides whether a solver exists.

Four refused files each have an accepted twin before the refused line: `LeakedPrivate`, `UndecidedIsNo`, `SameWitness`, `ForgottenConstraint`. The last is a solver that ignores what it is told.

Two faults were put into `Owing` on a copy: hiding forgot what was owed, and a stop was reported as a refutation. Agda refused each at the law concerned.

## 7. Trust and limits

| Root | Class | Our modules reached, itself included |
| --- | --- | --- |
| `Finite` | verified core | 6 |
| `Signature` | verified core | 7 |
| `Client` | verified core | 8 |
| `Booleans` | verified core | 8 |
| `Table` | verified core | 9 |
| `Owing` | verified core | 11 |
| `Aged` | verified core | 13 |
| `Controls` | verified core | 18 |

- `agda/caf2/run.sh roots` gave its verdict, compatible core, for the eight together. Each reaches the same eight builtin modules, which the trace lists. None reaches `Agda.Builtin.Strict`. There is no postulate and no executable support.
- **Machine-checked:** §§2 to 4, the universal property, and §6. **By argument:** the list in §5. **Measured:** nothing.
- **The table is independent of CA13H's solver.** It imports the language with its meaning, and neither the store nor its enumerator.
- **All three solvers work on Booleans.** The signature allows other elements. No instance with another domain was made.
- **The client observes possibility.** It doesn't count, list, or continue with an open answer. The laws are about sets of valuations and say nothing about derivations, order or fuel of the runtime's search.
- **`owing` works off everything when it hides**, whatever its budget. An unknown can't be dropped while a constraint on it is owed. A solver that delays this too would have to keep hidden unknowns in its store.
- **No claim about speed.** The table has 2ⁿ rows at the start.

## 8. Reproducing this

- Modules and refusals: `agda/scripts/check.sh modules studies1 studies2`, or the whole check without arguments.
- The audit: `agda/caf2/run.sh roots` with `clients/CA15C/` before each of `Finite.agda`, `Signature.agda`, `Client.agda`, `Booleans.agda`, `Table.agda`, `Aged.agda`, `Owing.agda` and `Controls.agda`. The inventory lines are in `agda/caf3/inventory/CA15C.tsv`.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
- The smallest witness: `Controls.tied-four`, and for the difference that single bits miss, `singles-same`.

## 9. Recommendation

1. **If a shared interface is wanted later, take these:** `start`, `tell`, `fresh`, `hide`, `check` and their laws. The client uses each of them. `add` and the law for restricting an extension serve only the lemmas on fresh unknowns, and can wait for a client.
2. **Keep the witness out of the client's answer**, or say that it is the solver's choice.
3. **Ask for `Complete` where an `unknown` can't be handled**, and never assume it.
4. **Leave `Entailing`, `Listing` and `Counting` out** until a client needs one. Completeness, entailment and listing have two instances each, and counting has one.
5. **Keep the signature private for now.** Three solvers over one kind of element don't show that it fits arithmetic or terms.

**The next decision, for the joint review:** can the other CA15 steps use this client interface, or do they need more of the store?

- **Refinable answers (CA15D)** go on with an open answer, which this client never does.
- **Pruning (CA15E)** needs the evidence that `refuted` carries, and not only the client's `no`.
- **Enumeration for fixed draws (CA15A)** needs more than these laws in any case, namely each occurrence, and the order for the whole outcome (§4).

No decision of Tim's is needed for this step to land.
