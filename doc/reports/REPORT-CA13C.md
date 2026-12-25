# Report: step CA13C (what a client was given after many releases)

24 December 2026 · Claude for Timothy Barbour · Brief [CA13C](../TASK-AGDA-PARALLEL-502.md#ca13c) · Review [during #502](../REVIEW-AGDA-DURING-502.md) · Trace [`doc/trace/CA13C.md`](../trace/CA13C.md) · Base `fc304421` · Sources [`agda/clients/CA13C/`](../../agda/clients/CA13C), [`agda/test/refused/CA13C/`](../../agda/test/refused/CA13C)

## 1. Answer

**After any mix of runs and collections, the client has the beginning of the search's answer list.** What it was given, then what waits in the state, then what the pending work will yield, are together the answers of the one bounded search, in order. This holds for every finite tree, fuel and trace.

**After a last run that finishes the work and a last collection, each occurrence was given exactly once.** An occurrence is a derivation, and not a value. At a cut these are the derivations that the fuel pays for. If the state then says `exhausted`, they are all derivations.

**The condition on the client is that it uses each state once.** Going on from a state whose answers were already taken gives them again. This is proved to be wrong whenever there was something to take.

CA11F's machine is used as it is. Everything is proved in the compatible core.

## 2. The smallest example

`Controls.both-sides` runs `choice a (ret 7) (ret 7)` with fuel 1: two transitions, a collection, one transition, a collection.

| Release | Value | Derivation |
| --- | --- | --- |
| 1 | 7 | left |
| 2 | 7 | right |

The values don't tell the two apart. The labels do (`which`), and the left 7 was given exactly once (`left-once`).

## 3. The account

A `Trace` is a list of operations: `go q`, at most `q` transitions, and `take`, which is CA11F's `collect`. Each operation is applied to the state that the one before returned. `releases` lists what each `take` gave, `delivered` joins these lists, and `after` is the state at the end.

| Statement, for every trace | Name in `Delivery` |
| --- | --- |
| Delivered, then waiting, then outstanding answers are those of the search | `three-parts`, `from-the-start` |
| The status of the work done and that of the work outstanding together give the search's status | `status-parts` |
| What the state has seen is what it had seen before, joined with the status of the work done | `seen-is` |
| A second `take` with nothing between gives the empty list | `second-empty` |
| Once everything is done and collected, all later releases are empty and the state doesn't change | `silent` |

**The two statuses** are computed apart. `processed` takes each run by itself, as if nothing had been seen before. `outstanding` is the meaning of the pending items. In `two-statuses` the first is cut and the second is not. In `other-statuses` it is the other way round. An empty release and a pause each say nothing about either.

**A client that decides as it goes** is covered too. A `Policy` chooses the next operation from the releases so far and the phase. Its operations form a trace (`played`).

## 4. Occurrences

**All labels are reconstructed, and none is in the program.** `Ghost` runs CA11F's labelled machine beside the client's trace and keeps the history of the releases with their derivations. Without the labels its history is the client's releases, one by one, and its state is the client's state (`history-erase`, `live-erase`). So the label of an answer depends only on the search's start, the trace and the answer's place.

It also has a simpler description. The answer at place k of what was delivered is the answer at place k of the search, and its label is the search's own `sound` there (`place-index′`, `label-sound`).

| Statement | Name in `Ghost` |
| --- | --- |
| After any trace, no label is there twice | `at-most-once` |
| Each label is a derivation whose price is within the fuel | `affordable` |
| At the end, each derivation within the fuel has one position, and no other | `exactly-once` |
| If the state then says `exhausted`, this holds for every derivation | `exactly-once-all` |

`Source` carries the last one to a generated program and the derivations of its source (`source-once`). The generated `twoWayPair` gives its one value in two releases, for two source derivations (`zeros-once`).

## 5. The end, and progress

**The end** (`Settled`) means that nothing is pending and nothing waits in the state. Then the delivered list and the state's status are the search's result (`settled-search`). After any trace, a run with quota for the remaining work and one `take` reach it (`closed`). A finished run alone doesn't: its answers may still be in the state (`uncollected`).

**Progress** depends only on the sum of the quotas, wherever the collections are (`by-sum`). The work is done exactly when that sum reaches CA11F's exact `work` (`done`, `done-only`).

For a schedule of quotas with a collection after each, the assumption is `Reaches`: some number of rounds has quotas that add up to the work. It is sufficient and necessary (`reaches-settles`, `settles-reaches`). It holds when no quota is zero (`positive-reaches`). Zeros in between do no harm (`now-and-then-given`). With zero for ever a started search never ends (`idle-forever`).

## 6. The condition on the client

A trace uses each state once, by its shape. Agda doesn't enforce this on a program that holds a state: it can name an old one again.

| What the client does | What it has at the end | Name |
| --- | --- | --- |
| Takes answers, and goes on from the state before that | Those answers twice | `replay-adds` |
| The same, and still has the right list | Only if there was nothing to take | `replay-right` |
| Lets two traces start from one state and joins what they give | Everything that was in it twice | `shared` |
| Drops a release | Those answers never. The state doesn't have them any more | `Controls.dropped` |

In `again` the client has 7, 7, 7 where the search has 7, 7. `again-labelled` shows that the left one came twice.

So a client must pass each state to at most one operation, go on with the state that comes back, and keep each release. A program that only supplies a `Policy` can't break the first two, since it is never given a state.

## 7. The controls

| Case of the brief | Name |
| --- | --- |
| Two consecutive collections | `twice` |
| A release at a cut with pending work | `at-the-cut`, `cut-to-the-end` |
| Equal values across a pause | `both-sides-given`, `which` |
| A finished run with an empty buffer | `still-finished` |
| An old state replayed | `again`, `again-labelled` |

`only-failures` is one more: every answer has been given, and the run is still paused. The client can't know yet that nothing more comes.

Five refused files each have an accepted twin: `ReplayedState`, `NotCollected`, `ZeroQuota`, `EqualValues`, `CutIsNotAll`.

## 8. Trust and limits

- **Machine-checked:** every named statement. The four modules are verified core by `agda/caf2/run.sh roots`. There is no executable support, no `Agda.Builtin.Strict` and no postulate.
- **Computed on closed trees:** `Controls` and the example in `Source`. They show that the definitions say what they should.
- **Not claimed:** anything after a crash. The state and the client's own list are both assumed to survive. Exactly once is about what `take` returned, and not about what a user saw.
- **Values may repeat**, and more fuel is another search. A higher fuel may put new answers before those already given (CA10E).
- **One client and one machine**, left first, on finite trees. No other store or order was tried.
- **Nothing was compiled or timed.** The count of transitions doesn't bound the time of one, as the review says.

## 9. Reproducing this

- The modules and refusals: `agda/scripts/check.sh studies1 studies2`. It finds the new group without a change to any list.
- The audit: `agda/caf2/run.sh roots clients/CA13C/Delivery.agda clients/CA13C/Ghost.agda clients/CA13C/Controls.agda clients/CA13C/Source.agda`.
- Versions: Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. The tested revision and its CI run are named in the pull request.

## 10. Recommendation

1. **Accept `from-the-start` and `exactly-once` as what CA11F's machine promises a client** that collects as it goes.
2. **Give interactive clients the policy interface**, in which they never hold a state. Then the condition of section 6 needs no discipline.
3. **Next decision, for the review:** should that interface be written as a client module of its own? It would need a loop without the fixed number of operations that `play` has, or a bound that comes from `work`.

No decision of Tim's is needed for this step to land.
