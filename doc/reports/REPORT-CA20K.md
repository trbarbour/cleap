# Report: step CA20K (replaying a checkpoint on the other store)

26 December 2026 · Claude for Timothy Barbour · Brief [CA20K](../TASK-AGDA-CA20.md#ca20k) · Trace [`doc/trace/CA20K.md`](../trace/CA20K.md) · Base `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54` · Sources [`agda/clients/CA20K/`](../../agda/clients/CA20K), [`agda/test/refused/CA20K/`](../../agda/test/refused/CA20K)

## 1. Answer

**A checkpoint can change the store, in both directions.** Replay CA19J's checkpoint of a history on either store, and every later reply has the answers and the status that the history itself would get. The answers also have the same certified origins.

**The two stores write the same checkpoint.** Counted by its own steps, the compressed store spends as many transitions as the list store for the same requests.

**A change in what a transition costs does invalidate stored checkpoints.** CA17B's search gives the same answers in the same order, but opens waiting choices one at a time. Replaying a checkpoint of the present search there delivers an answer twice.

## 2. What is proved

For every finite tree, first limit and lists of requests from the public start. A *reader* is a state, a beginning, a reply to a request and a status. Its states are abstract, so nothing can be said of them. The *reference* is `CA11J.Rounds` with the list.

| Statement | Name |
| --- | --- |
| `Faithful`: from the beginning, a reader gives the reference's replies to every list of requests | A definition, in `Readers` |
| A faithful reader, after the replay of a reference history's checkpoint, gives the replies that the history would get | `ported` |
| That replay itself hands over all that was delivered, with the right status | `ported-page` |
| The checkpoint of a faithful reader's own history, replayed on the reference, goes on as that history would | `back` |
| The same on the reader itself | `again` |
| If a reader does nothing with quota 0 and `ported` holds for it, it is faithful | `only-if` |
| Both stores are faithful | `Stores.faithful` |
| So a checkpoint goes from either store to either store | `Stores.across` |
| Both stores count the same transitions, and give the same checkpoint for the same requests | `same-count`, `one-checkpoint` |
| After the replay on one store and after the history on the other, equal places of the next pages have equal origins | `origins-kept` |

**The reverse direction needs no further hypothesis.** The same list of requests is a history of both stores, and `Faithful` relates their replies. For another reader, `Faithful` is exactly what is missing.

**How it is proved.** Later replies after a history are the rest of the replies to a longer list of requests. So agreement from the beginning is enough, and CA11J already has that for the two stores (`same-replies`). The planning round's probe had the forward direction through a relation between states. I replaced that by the hypothesis on replies, which also covers other readers.

## 3. Smallest separating example

The tree `pairs` has two answers 7, and two choices wait before the first. The first limit is 1.

| Search | First 7 after | After the replay of the checkpoint 1, 1, 5: the next two answers |
| --- | --- | --- |
| The present one, either store | 5 transitions | 7 |
| CA17B's, one choice at a time | 7 transitions | 7, 7. The first of these had already been delivered |

These are `equal-values`, `two-later` and `given-twice`. With a large quota both searches give the same (`same-order`), so a test without small quotas wouldn't notice.

## 4. Controls

| Case asked for | Name | What it shows |
| --- | --- | --- |
| A page of equal values | `equal-values` | The second 7 comes once, and after it nothing |
| A gap of failures | `gap-of-failures` | The compressed store counts 6 for a history that failed after its answer. Then the next small request gets an answer, and after 3 it doesn't |
| Different first limits | `first-limits` | The numbers 1 and 3 with limits 1 and 2: the next answers are 1, 2 and 2, 3 |
| Exchanged branch label | `exchanged-labels`, `exchanged-wrong` | On the page after a replay, two answers (2, 0) have their origins exchanged. All values agree, and the place refutes it |
| Another cost | `unfaithful` | The hypothesis fails for CA17B's search |

**Three refused files, each with an accepted twin:** `WrongStore` (the list's session given to the compressed store), `OtherCost` (CA17B's search taken for the present one after a replay) and `ExchangedLabels` (the theorem's proof offered for the reader with exchanged labels).

## 5. When a stored checkpoint stays valid

A change to the search keeps stored checkpoints valid if every list of requests from the beginning still gets the same replies. That includes requests with small quotas, since quotas count transitions. So:

- another store, or another layout of the state: valid;
- a faster lookup that is still one transition: valid;
- splitting a transition, joining two, or charging something that was free: **not valid** in general;
- another first limit, tree or order: not valid.

## 6. Limits

- Finite trees and steps of one, as in CA19I and CA19J.
- `only-if` assumes that quota 0 changes nothing in the reader. Both stores do that.
- The origins are compared for the two stores only. A reader as such has no certificate.
- The counts are specifications. Neither shared session reports its transitions.
- Nothing was compiled or timed.

## 7. Recommendation

1. A client may store a checkpoint and choose the store again when it goes on.
2. Give the counting rule a version, and store that with every checkpoint. Change the version whenever a transition's meaning changes.
3. If CA17B's steps are ever adopted in the shared session, treat all older checkpoints as invalid. The first limit and the number of answers still say where to go on.
4. Test a new reader with small quotas, not only by its answers.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca20k/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`
- `CLEAP_AGDA_BASE=790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54 agda/scripts/check.sh`

The third runs all eight parts, and CI runs the same parts on every head of the pull request.
