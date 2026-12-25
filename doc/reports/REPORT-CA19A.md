# Report: step CA19A (the solver for repeated and decided keys)

25 December 2026 · Claude for Timothy Barbour · Brief [CA19A](../TASK-AGDA-CA19.md#ca19a) · Review [through #652](../REVIEW-AGDA-THROUGH-652.md) · Trace [`doc/trace/CA19A.md`](../trace/CA19A.md) · Base `c353322` · Sources [`agda/clients/CA19A/`](../../agda/clients/CA19A), [`agda/test/refused/CA19A/`](../../agda/test/refused/CA19A), [`agda/ca19a/`](../../agda/ca19a)

## 1. Answer

**CA15A's solver can stand in for the search for any word of keys and any earlier decisions.** Keys may be repeated, decided before, or both. The solver itself is unchanged. It gets a few more guards, and the client compares its fuel with CA18D's `need`.

**The outcome is the same at every fuel:** values, repetitions, order and status. This is `Client.same-outcome`, proved in the verified core with no hypothesis on the keys.

**The fuel stays the search's price.** The solver may refute the guards at once, and the search is still cut below `need`. So the comparison comes first, also for a contradiction.

This lifts the restriction to distinct open keys in CA15A. Programs whose later draws depend on earlier bits are still outside.

## 2. The translation

`Compile.added` reads the word from left to right. At each position it looks at what the key stands for so far.

| The key at this position | What is added | Fuel |
| --- | --- | --- |
| New and open | Nothing | One unit |
| New here, decided before | This position equals the decided bit | None |
| Seen at an earlier position | The first position with this key equals this one | None |

**So each position adds one guard or costs one unit.** The number of added guards and `need` together are the length of the word (`number`).

**A decided key gets one constant, however often it stands in the word.** Its repeats refer to its first position. Only the latest decision on a key counts, as in the search.

The guards are in CA14C's language of conditions between positions. CA15A translates them for the store like any others.

## 3. What is proved

All of this holds for every length, word, list of decisions and conjunction of guards.

| Statement | Name |
| --- | --- |
| The added guards hold exactly for CA18D's consistent rows | `Compile.added≅consistent` |
| Added guards and units of fuel make up the length | `number` |
| The solver's list is the list that the search gives with enough fuel | `Client.same-list` |
| **A path that returns a row is the same as a position of the row in the solver's list** | `path≅position`, `paths≅positions` |
| It is also the same as a proof that the store admits the row | `path≅member` |
| The paths of a visible result are the solver's rows above it | `fibre`, `fibre-listed` |
| **The outcome at every fuel, if the client compares the fuel with `need`** | `same-outcome` |
| The solver's list, called exhausted, is the outcome for exactly the fuels from `need` on | `outcome-exactly` |
| For distinct open keys nothing is added, and the client is CA15A's | `nothing-added`, `as-before` |

**The two inverse maps come before any projection.** `path≅position` is about whole rows. `fibre` then follows any function of the row, so copies of a visible value stay.

The proof uses CA15A's `in-order` and `store-means` and CA18D's `at-every-fuel`, `positions` and `row-path` as they landed. New are the translation, its meaning and its number of guards.

## 4. The cases of the brief

| Case | Result | Name |
| --- | --- | --- |
| Empty word | One row at fuel 0 | `empty` |
| Everything decided before | One row at fuel 0. Two constants and one equality for three positions | `all-preset` |
| A shadowed decision | The later one counts | `shadowed` |
| The keys in the other order | The same list of rows. Positions decide the order, not names | `other-order` |
| Guards against a repeat, or against a decision | No row. Exhausted from fuel 1 on, and cut at 0 | `incompatible`, `against-decision` |
| Only the first position is returned | Each value twice, as in the search | `visible-twice` |
| One unit short | Nothing, cut | `one-short` |

The smallest case that CA15A didn't cover is one key drawn twice (`twice-solved`). The solver now gives two rows, and without the added guard it gives four.

## 5. The replay

**All 13,662 cases of CA18D's experiment agree.** They are the words of up to four positions over two keys, with every state of the two keys, one guard and the fuels 0 to 2. Agda runs the new client. The expected outcomes come from CA18D's Python account, which lists and filters rows and has no search and no translation. CA18D ran the search itself on the same cases. The replay also compares the number of added guards for each word and state.

**The two faults of the brief are visible in most cases.**

| Wrong client | Cases that differ | Smallest case |
| --- | --- | --- |
| Compares the fuel with the length of the word | 10,440 | `length-wrong` |
| Leaves out the equalities for repeats | 8,414 | `repeats-needed` |

**Here a decided key does show a forgotten repeat** (`decided-shows-it`). In CA18D it can't, because there each position is compared with the decision. Here only the first position is.

The same two faults were also put into the modules on a copy, and two more: no constant for a decided key, and no added guards at all. Agda refused the proof about the changed definition each time.

Four refused files each have an accepted twin before the refused line: `LengthCharged`, `RepeatForgotten`, `KeysNotCompiled`, `ContradictionIsFree`.

## 6. Trust and limits

| Root | Class | Modules reached, builtins and itself included |
| --- | --- | --- |
| `Compile` | verified core | 20 |
| `Client` | verified core | 29 |
| `Controls` | verified core | 30 |

- `agda/caf2/run.sh roots` gave its verdict, compatible core, for the three together. There is no postulate and no executable support.
- **Machine-checked:** all statements of §§3 and 4. **Finite check:** the replay of §5, run by hand and not in CI. **Measured:** nothing. Nothing here says that the solver is faster.
- **The client computes `need` by comparing keys.** That takes a number of comparisons that grows with the square of the word's length. Its cost isn't compared with the search's.
- **All draws come first, then the tests, then a function of the row.** A key that depends on an earlier bit is not covered, and neither is a test between draws, whose early failure can need less fuel.
- **The guards are equalities and disequalities between bits,** as in CA13H and CA14C.
- **It is a model.** No generated program is translated into this form here.

## 7. Reproducing this

- Modules and refusals: `agda/scripts/check.sh modules studies1 studies2`, or the whole check without arguments.
- The replay and the changed modules: `nix-shell agda/toolchain.nix --run 'python3 agda/ca19a/replay.py'`, about two minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca19a/roots.txt)`. The inventory lines are in `agda/caf3/inventory/CA19A.tsv`.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.

## 8. Recommendation

1. **Accept `solved` with `need` as the solver's contract for a fixed word.** It replaces CA15A's hypotheses on the keys, and agrees with CA15A where those hold.
2. **Keep the keys out of the solver.** They become ordinary guards, so any solver that meets CA14C's `InOrder` could be used the same way.
3. **Compare the fuel before looking at the solver's verdict.** A refutation says nothing about the status.

No decision of Tim's is needed for this step to land.
