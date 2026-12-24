# Report: step CA9B (which store representations are interchangeable)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CA9B](../TASK-CA9B.md) · Trace [`doc/trace/CA9B.md`](../trace/CA9B.md) · Base `68e2d394` · Sources [`agda/clients/CA9B/`](../../agda/clients/CA9B), [`agda/test/refused/CA9B/`](../../agda/test/refused/CA9B), [`agda/ca9b/`](../../agda/ca9b)

## 1. Answer

**Two stores may replace one another as soon as both keep three laws about lookup.** The laws say what lookup returns on the empty store, at a key just written, and at every other key. The only thing asked of the keys is that their equality can be decided. For every client built from lookup and update, equal observations at the start give equal results and equal observations at the end. This is proved in the core's mode, with no extensionality, quotient or univalence.

**We recommend the relation between states.** Normal forms are worth adding where states must be compared or kept small. The quotient gave the clients nothing more, and it can't be compiled.

| | Relation | Normal forms | Set quotient |
| --- | --- | --- | --- |
| Needs of the keys | decidable equality | also a complete enumeration without duplicates | decidable equality; the enumeration for the comparison with tables |
| Needs of the values | nothing | nothing | they form a set |
| When are two states equal? | they aren't; they agree | as lists, on the invariant | as elements of the quotient |
| Work for a second client | none | none | none |
| Work for another store | its three laws | its three laws, and its invariant | a quotient of its own, or an equivalence |
| Mode | core | core | full Cubical |
| Runs when compiled | yes | yes | no |

## 2. The contract and the client theorem

`Contract.Store` has a type of states, `empty`, `lookup` and `update`. `Contract.Lawful` has the laws `empties`, `same` and `others`. `Stores` defines each store by itself, and `Laws` and `Normal` prove the laws.

| Store | State | Laws |
| --- | --- | --- |
| `lists` | bindings, the first match counts, new ones in front | `lists-lawful` |
| `tables` | a function from keys to optional values | `tables-lawful` |
| `rows` | the table written out, one cell for each key | `rows-lawful` |
| `normals` | a list, normalised after each update | `normals-lawful` |

A client (`Clients.Client`) is a finite tree that ends with a result, looks up a key and goes on according to the answer, or writes. Its type names no state, so it can't inspect one. The refused file `ClientSeesState` tries.

- **`same-run`** is the client theorem: from states that agree, any client gives equal results and final states that agree. It is proved by induction on the client, for any two lawful stores.
- **`only-agreement`** is the converse: if all clients give equal results from two states, the states agree. So agreement of lookups is exactly what clients see.
- **No law can be left out.** For each law, `Controls` has a store that keeps the other two and a client that tells it from the lists: `primed`, `appending` and `wiping`. That is the sense in which the interface is smallest. It doesn't say that two stores with the same fault would differ.

`Examples` uses the theorem on `guarded` (a read decides whether there is a write) and `exchange` (a read decides what is written, and which key is read last). Each is one line. The theorem holds from any related states, not only from empty ones.

## 3. The three routes

**Relation.** `agree-empty` and `agree-update` follow from the laws for any two stores. The proof of the theorem and these lemmas take about 25 lines, and the laws of lists and tables six lines each.

**Normal forms.** `normal` lists the present entries in the order of an enumeration. The invariant `InOrder` is stated without mentioning `normal`.

| Fact | Level of equality | Name |
| --- | --- | --- |
| Table to list to table | equal at each key | `table-round-trip` |
| List to table to list, any list | equal lookups | `normal-agrees` |
| List to table to list, on the invariant | equal lists | `normal-fixes` |
| Idempotent, and unique on the invariant | equal lists | `normal-idempotent`, `normal-unique` |
| Rows that agree at each key | equal rows | `rows-equal` |

Another enumeration changes the list and even the invariant (`forms-differ`, `not-in-the-other`). It changes no lookup (`other-order-agrees`), and not the number of entries (`same-size`).

**Quotient.** `Quotient` identifies lists that agree, using the core's relation and lemmas.

- The relation is an equivalence (`~-equivalence`), and it is exactly equality in the quotient (`exactly`).
- `updateQ` needs only the congruence law, because the quotient is itself a set.
- `toTable` leaves the quotient for optional values, and there the target must be a set. The refused file `QuotientWithoutSet` leaves the hypothesis out.
- With an enumeration, `toTable` and `fromTable` are inverse (`to-from`, `from-to`), so the quotient is equivalent to the type of tables (`quotient≃table`). This uses extensionality of functions, which holds in Cubical Agda.
- **The hypothesis on the values is necessary.** If there is a key and the two types are equivalent by any map, the values form a set (`values-form-a-set`). The keys always do, since they can be decided.
- `representative` computes a list from a class through the enumeration. No choice is assumed. On a closed class it reduces (`closed`), and another enumeration gives another representative.
- By univalence the quotient and the tables are equal as stores with their operations (`stores-equal`). The client theorem then follows without induction (`clients-equal`), but for these two stores and from the empty state only. The quotient also keeps the core's contract, so `same-run` applies to it (`any-client`), which is shorter and says more.

## 4. The controls

| Control | Result | Where |
| --- | --- | --- |
| 1. Permutation | Bindings with distinct keys may be permuted at will. More generally, neighbours with different keys may change places in any list. Two bindings of one key may not. | `distinct-permuted`, `permuted-agrees`, `duplicates-differ` |
| 2. Hidden binding | `(x,1)` alone, and with `(x,7)` behind it, agree on every client. No encoding of tables that respects lookups is an inverse on raw lists. | `hidden-from-clients`, `no-raw-inverse`; refused: `RawInverse` |
| 3. Append behind | After writing 1 and then 2 at `x`, the client reads 1. The law `same` fails, and the other two hold. On a key without a binding the fault doesn't show. | `appending-sees-old`, `appending-breaks-same`, `appending-new`; refused: `AppendingIsLawful` |
| 4. Raw length, or removing the first binding of a key | Each tells the two lists of control 2 apart, so neither is an operation on the quotient. | `length-breaks`, `pop-breaks`, `no-length`, `no-pop`; refused: `LengthOfQuotient` |

**What a sound abstraction needs for control 4.** With `pop`, the observation must be all the values of each key in order. `Histories` proves that lookup is the head of this history, that `pop` takes its tail, and that all three operations respect equal histories. For the raw length it is enough to keep the length beside the lookups, since each update adds one (`length-update`). We didn't write client theorems for these two larger interfaces.

## 5. What runs

`agda/ca9b/check.sh` compiles `Script.program`, which takes a store and a client as its input. All four working stores and the faulty one run the same 24 scripts, and print what a table written by hand expects (120 runs). `ScriptProof.same-output` proves about that very program that lawful stores print the same for every script.

- **Generated:** 20 modules, 78 kB of Haskell. Of this step they are `Keys`, `Contract`, `Stores`, `Clients` and `Script`. The proofs are in modules of their own, so none is compiled.
- **The quotient:** Agda accepts a program that runs a client on it, and the backend refuses it, since it needs full Cubical (`MainQuotient`, `CubicalCompilationNotSupported`). Nothing that runs needs a representative: lists and tables look up without one.

**Costs**, in user seconds, three runs each, on a shared cloud machine with four cores. One key is written once, the other many times, and then the first is read many times.

| Writes, reads | `lists` | `tables` | `rows` | `normals` |
| --- | --- | --- | --- | --- |
| 200 000, 0 | 0.06–0.10 | 0.06–0.08 | 0.07–0.16 | 0.17–0.22 |
| 0, 200 000 | 1.03–1.08 | 1.09–1.20 | 1.05–1.09 | 1.06–1.11 |
| 10 000, 2000 | 0.16–0.19 | 0.30–0.35 | 0.00–0.01 | 0.01 |
| 20 000, 2000 | 0.27–0.28 | 0.59–0.81 | 0.01 | 0.01–0.03 |
| 20 000, 4000 | 0.46–0.83 | 0.98–2.05 | 0.00–0.01 | 0.00–0.01 |

**A table as a function is as redundant as the list when it runs.** Each update wraps the function once more, so a read walks through all later updates. The contract doesn't show this. Only the states that are written out, `rows` and `normals`, stay as small as the number of keys. With two keys this says nothing about large key types, where they would cost more per operation.

## 6. Trust and limits

- **Compatible core:** everything but `Quotient`. These modules are in the mode `--safe --cubical-compatible`, which can't import a Cubical module (refused: `RunsQuotient`). No result there depends on univalence.
- **Experimental:** `Quotient` is in full Cubical Agda, where Agda issues 9031 and 9032 make an empty type inhabited in spite of `--safe` ([CA8 §4](../TASK-CA8.md#4-foundational-safeguards)). It names neither primitive. `stores-equal` uses univalence, whose library definition rests on `primGlue`. No verdict of sections 2, 4 (controls 1 to 3) or 5 rests on this module.
- **Trusted:** Agda, its GHC backend, GHC, one postulate for input and output in `agda/ca9b/Main.agda`, and the shell comparison.
- **The driver isn't in CI.** `agda/scripts/check.sh` checks the modules and the refusals. `agda/ca9b/check.sh` is run by hand.
- **The table of expected outputs had one error of ours.** In the script `wx9wy8wx7mxyrywx6` we had first written `998` for the faulty store. Its copy to `y` lands behind the 8, so `898` is right. The program had it right.
- **Sizes:** the proofs are for any keys and values with the stated hypotheses. The examples, controls 2 to 4 and the runs use two keys and numbers.

## 7. For a store of constraints

**Agreement key by key doesn't carry over.** `Joint` has the smallest example. One store says that `x` and `y` are equal, the other says nothing. Each key alone may have the same values in both (`agree-alone`). Their joint solutions differ (`free-allows`, `linked-refuses`). After adding `x = true` to both, `y` may still be false in one only (`not-kept`). So that agreement isn't even kept by the next operation.

A later study would have to add the following. These are proposals, with nothing proved.

1. **Joint models.** The observation is the set of solutions for all visible variables together, and adding a constraint intersects it.
2. **Aliasing.** Two names of one unknown must be observed as equal, and a write through one must show at the other. Keys here are always apart.
3. **Hidden variables.** Solutions are compared after hiding the private unknowns, up to their renaming. A new unknown must not clash with one that is hidden.
4. **Cuts.** A store that hasn't decided yet is a third answer besides solvable and unsolvable.

The method can stay: name the observations, prove that each operation keeps the agreement, and get all clients by one induction. The larger observations are where the work is.

## 8. Recommendation

- Use the relation with explicit laws. In Lean it needs no quotient and no new assumption, and matches the brief for REP4.
- Prove agreement with a written-out normal form when a state must be printed, compared or kept small. Say which enumeration it uses.
- Use a quotient only if a client needs states with equal lookups to be *equal*, and then keep it out of what runs.
- Look at the cost of a representation by itself. No proof here sees it.

No decision is needed from Tim before the joint review. The production store is unchanged.

## 9. To repeat

```text
agda/scripts/check.sh        # the study's check: modules and refusals of this step included
agda/ca9b/check.sh           # compile and run the stores, 20 seconds
agda/ca9b/check.sh costs     # the same, and the table of section 5
```

Both were run on `7189df8c`, whose Agda files are those of this PR, with Agda 2.8.0.2, cubical 0.9 and GHC 9.12.4. The study's check accepts 74 files and confirms 61 refusals, in 11.7 minutes on four cores with other work beside it. Of these, 14 and 6 are this step's. All earlier routes, clients and the faulty generator behave as before.
