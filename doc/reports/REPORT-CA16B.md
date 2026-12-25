# Report: step CA16B (what a client of the compressed machine was given)

25 December 2026 · Claude for Timothy Barbour · Brief [CA16B](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-AFTER-559.md#ca16b) · Trace [`doc/trace/CA16B.md`](../trace/CA16B.md) · Base `699aec04` · Sources [`agda/clients/CA16B/`](../../agda/clients/CA16B), [`agda/test/refused/CA16B/`](../../agda/test/refused/CA16B)

## 1. Answer

**Yes: the pausing search with compressed decisions gives each answer once, and the right one when two answers are equal.** For every finite tree, fuel and sequence of runs and releases, it shows its client the same as the list machine, operation by operation. When everything is done and collected, each derivation that the fuel pays for was given exactly once. If the state then says `exhausted`, that is every derivation, also of the program's source.

**Equal values are not enough to conclude this.** Two states can show the same for ever and still have two equal answers exchanged. So the proof carries a further invariant: each pending item names its derivations as the reference does.

**The condition on the client is the same as before.** It must use each state once.

CA13B's machine is used as it is, without labels. Everything is proved in the compatible core.

## 2. The smallest example

The generated `twoWayPair` has the value (0,0) for two source derivations. `Source` runs it with fuel 1 as `go 3, take, go 2, take`.

| Operation | Released | Phase | Pending | Derivation |
| --- | --- | --- | --- | --- |
| `go 3` | | paused | 1 | |
| `take` | (0,0) | paused | 1 | left (`first`) |
| `go 2` | | exhausted | 0 | |
| `take` | (0,0) | exhausted | 0 | right (`second`) |

`zeros-once` says that each source derivation was given exactly once.

With the two labels exchanged at the root, the program and its releases are the same (`crossed-unseen`), and the names come out as right, then left (`crossed-names`).

## 3. The two machines, seen by a client

The traces are those of CA13C: `go q` for at most `q` transitions and `take` for a release. Each operation gets the state that the one before returned.

| Statement, for every trace | Name in `Run` |
| --- | --- |
| After every operation, equal chunk, phase and pending count | `same-views` |
| Equal releases, with the same boundaries | `same-releases` |
| The states left behind correspond item by item | `after-alike` |
| The same at every prefix, and what comes later changes nothing in it | `at-each-prefix` |
| Delivered, waiting and outstanding answers are together those of the search | `three-parts` |
| What was cut and what will be cut give the search's status | `two-statuses` |
| At the end, the delivered list and the status are the search's result | `settled-search` |
| A run with enough quota and one `take` reach the end | `closed` |

What is outstanding is computed by CA11C's own search from each item's trie.

## 4. The names

**The labelled run follows the store.** `Names` has a second run beside the machine. At each choice it takes the branch that the trie decides, and passes the names on along that branch. It knows nothing of the list of decisions. Without the names it is CA13B's machine, transition by transition (`resume-erase`).

**The relation.** Two pending items correspond when they have equal fuel, equal subtrees, stores that agree on every key, and names that agree: whatever a derivation is called on one side, the derivation along the same branches is called on the other (`Named`). Each transition preserves this (`advance-alike⁺`). So the histories are equal, chunk by chunk, with their labels (`Once.follow-alike`).

**Why values are too weak.** `Controls.crossed` has two pending items with each other's names. Erased, it is equal to the right state. CA13B's relation holds for it, and the one with names is refuted (`too-weak`).

**What can't go wrong.** In a transition on an arbitrary tree, the left item can't even be written with the right branch's names, because the types differ (`CrossedStep`). An exchange needs two sides whose types happen to be equal, as in a tree with two equal answers.

## 5. Exactly once

| Statement | Name in `Once.Received` |
| --- | --- |
| After any trace, no label is there twice | `at-most-once` |
| Each label is a derivation whose price is within the fuel | `affordable` |
| At the end, each derivation within the fuel has one position and no other | `exactly-once` |
| If the state then says `exhausted`, every derivation has | `exactly-once-all` |
| The same for source derivations | `Source.source-once` |

The label of a position is computed from the compressed run's own history. The four statements come from CA13C, through the equality of the histories.

## 6. If a client uses an old state again

This holds for any state that corresponds to one of the reference, so for every state on a run from a root. `owes σ` is what waits in the state and what its pending work will yield.

| What the client does | What it has at the end | Name |
| --- | --- | --- |
| Goes on from σ to the end | `owes σ` | `pays` |
| Takes the answers, and goes on from the state before that | The answers that waited, and then all of `owes σ`: those that waited come twice | `replay-adds` |
| The same, with names | The same derivations come twice, and not only equal values | `replay-names` |
| Lets two traces start from one state and keeps both | Everything of `owes σ` twice | `shared` |
| Goes back to σ, and drops what the first way gave | The right answers | `either-way` |
| Drops a release and goes on | Those answers never | `Controls.dropped` |

So nothing in the state itself is damaged. An update of a trie makes a new one, and a waiting item keeps its own. What changes is only that the client is given something again. In `again-names` it is the left 7 that comes twice.

## 7. Controls

| Case | Name |
| --- | --- |
| Quota zero, repeated and empty releases | `idly-seen`, `idly-names` |
| Four equal answers under keys that part after 20 bits, released one by one while an item waits | `fours-names`, `right-store` |
| A cut with work still pending | `cut-and-pending` |
| Settled at a cut: 0 and 2 once, and 1, which costs 3, never | `settled-cut`, `zero-once`, `two-once`, `one-never` |
| Finished, with the answers still in the state | `full` |

Five refused files each have an accepted twin: `CrossedNames`, `CrossedStep`, `CutIsNotAll`, `NotCollected`, `ReplayedState`.

## 8. The hybrid search

CA14G's hybrid search is newer than the brief. It raises a price limit step by step and keeps the subtrees that were too expensive. The reference here is the depth-first search at a fixed limit, so **nothing in this report carries over to the hybrid by itself**. I didn't read or use its code. From its description it would need:

1. **Another reference.** Its answers come in another order, so equal chunks can only be asked against an uncompressed hybrid machine, and not against this one.
2. **Names for the subtrees that are kept**, with the invariant of section 4 for each of them. The way in which they are put aside and taken up again must preserve it.
3. **An account with one more part**: delivered, waiting, outstanding at this limit, and kept for a higher one. "Exactly once" then also has to say that no subtree is both kept and searched.
4. **Another reading of a cut.** Here a cut path is gone. There it is only waiting, so "exhausted" and the price bound are statements about the limit reached.

The labelled step, the relation and the lemmas on histories should be reusable for the part within one limit. That is my estimate and not a result.

## 9. Trust and limits

- **Machine-checked:** every named statement. The five modules are verified core by `agda/caf2/run.sh roots`. There is no executable support, no `Agda.Builtin.Strict` and no postulate. Effective options are `--safe --cubical-compatible`, with `-W error` from the library file.
- **The study's whole check** (`agda/scripts/check.sh`) passed in all seven parts that it had at the starting commit. The audit of the roots, added since, passes on main at `17cd2ef`, and its lines for this step are in `agda/caf3/inventory/CA16B.tsv`. It found the new group without a change to any list: five modules accepted, five files refused as expected.
- **Not claimed:** that values are unique, anything after a crash, or more than what `take` returned.
- **One machine and one order**, left first, on finite trees. A higher fuel is another search.
- **Nothing was compiled or timed.** CA13B's report has the measurements, among them the memory that many pending items cost.
- **Still unsafe to adopt without care:** a client that holds states can use one twice, and Agda doesn't stop it. A client loop that never gives out a state avoids this. It is CA14B's subject, and I didn't compare with it.

Replay: `agda/scripts/check.sh studies1 studies2`, and `agda/caf2/run.sh roots clients/CA16B/Run.agda clients/CA16B/Names.agda clients/CA16B/Once.agda clients/CA16B/Source.agda clients/CA16B/Controls.agda`.

## 10. Recommendation

Accept `same-views` and `exactly-once` as what CA13B's machine promises a client, equal to the list machine's promise. The choice of store is then only a matter of time and memory.
