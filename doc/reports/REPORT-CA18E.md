# Report: step CA18E (what a cached round of the hybrid search may replay)

25 December 2026 · Claude for Timothy Barbour · Brief [CA18E](../TASK-AGDA-CA18.md#ca18e) · Trace [`doc/trace/CA18E.md`](../trace/CA18E.md) · Baseline `e246aad5` · Sources [`agda/clients/CA18E/`](../../agda/clients/CA18E), [`agda/test/refused/CA18E/`](../../agda/test/refused/CA18E), [`agda/ca18e/`](../../agda/ca18e)

The brief came to `main` after the baseline, so its link works once this step is merged.

## 1. Answer

**A finished round of the hybrid search can serve another caller if that caller answers every question of the round as the first one did.** The questions include those about open keys and those on the way to failures. The record then gives the caller the exact state in which its own machine would stand: the same answers, and the same choices waiting in the same order. These are proved in the verified core, for every tree, limit and pair of callers.

Two conditions matter, and each has a counterexample if it is dropped:

- **What waits must be moved to the new caller.** The record keeps a waiting choice with the decisions that the search itself made. The new caller's decisions are put behind them. If the first caller's whole path is copied, the next round gives wrong answers (`paths-not-copied`).
- **The check covers one round only.** The next round asks about more keys. A caller that fits the first round can always go on from the restored state by itself. To take the next round from the record too, it must also fit what that round asked (`first-is-not-final`).

**No shared cache is proposed, and nothing here says that reuse would be faster.**

## 2. What a record holds

The search is `Keep` of [CA14G](REPORT-CA14G.md), imported and unchanged. A round ends when nothing is pending. It leaves the answers and a list of open choices that the limit stopped.

A `Round` has two parts:

- **The run of [CA16C](REPORT-CA16C.md), unchanged.** It has each answer with its own decisions and its spare fuel, the status, and the list of questions with their answers. A key that was open is a question like any other.
- **What waits.** An `Owed` choice has the search's own decisions, its key and both sides. `at ε` turns it into the machine's `Waiting` for the caller ε.

The record belongs to one tree and one limit. The next round belongs to one step from that limit to the next. These are arguments of the theorems, and the questions don't show them: limits 0 and 1 can ask the same and leave different rounds (`same-questions`, `limit-not-forgotten`).

## 3. What is proved

Let δ be the first caller and ε the second.

| Statement | Name |
| --- | --- |
| **If ε fits the questions of the first round, its first round is the same**: answers in order, own decisions, spare fuel, status, questions, and what waits | `Replay.same-first` |
| The same for a later round, from the same waiting choices and with the same step | `same-next` |
| The same for any number of later rounds, if ε fits all their questions together | `same-rounds` |
| The same with each answer marked by its branches, CA17A's label, on the check of the plain round | `same-labels` |
| **CA14G's machine stands in the restored state after the first round**, whatever its pauses were | `Machine.first-state` |
| The same after a later round, from any state between two rounds | `next-state` |
| **For a caller that fits, the restored state is that of its own machine** | `first-replayed` |
| **One more resume gives the same state, for every step and quota.** So does any other use of the state | `one-more`, `go-on` |
| If ε fits the next round too, that round can also be taken from the record | `next-replayed` |
| A moved choice knows the search's own decisions first, and the caller's decision on every other key | `own-first`, `caller-kept` |

So **one further resume needs no extra premise**, because the new caller's machine asks its own questions there. The extra premise is needed only for replaying the next round.

`Fits` is sufficient and not necessary, as in CA16C: two sides can be equal by chance.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| Two callers that agree on `a` and differ on `b`, which is first asked in the next round | The first round is shared. The next rounds give 0, 2 and 1, 2 | `b-right-fits`, `next-differs` |
| The second caller goes on from the restored state | 1, 2, as with its own search | `goes-on`, `by-theorem` |
| Wrong: the first check taken as final | The second caller would get 0 | `first-is-not-final` |
| Wrong: paths copied whole | The same wrong 0 | `paths-not-copied` |
| The same in the middle of a round | The pending items hold the first caller's `b` | `paused`, `paused-copied` |
| Wrong: only the next round's questions checked | That round doesn't ask again for the key that waited. A caller that has decided it gets both sides | `next-not-alone` |
| Wrong: another limit | Same questions, another round | `limit-not-forgotten`, `step-matters` |
| **Only failures** | No answer, and two questions. For a caller that has decided the second key nothing waits, so the status is another one. Comparing answers doesn't show it | `barren-round`, `answers-not-enough` |
| **Nothing waits** | Every later round is empty for every caller, and asks nothing | `coin-done`, `nothing-more`, `machine-rests` |
| Two waiting choices with different decisions | Both are moved in order. An unrelated binding of the caller stays and is used in the next round | `in-order`, `both-used` |
| Wrong: the search's own decisions dropped | A key met again is opened again | `own-needed` |
| A caller that fits both rounds | Both are taken from the record | `taken` |

Six refused files each have an accepted twin before the refused line: `FirstIsFinal`, `CopiedPaths`, `NextAlone`, `OtherLimit`, `FailedQuestion`, `WaitingOrder`.

## 5. Checks by computation

`agda/ca18e/rounds.py` has an account without a search, a frontier or a resume. It follows each way from the root to a leaf by itself and notes where it ends and what it asked. A later round is what the higher limit has and the lower one hasn't.

**A finite count in this model.** It takes all 202 trees with at most two choices on a way, two keys, limits 0 and 1, a step of one, and all 81 pairs of callers. That makes 32,724 cases. The model agrees with the theorems in each.

| | Cases | Next round differs |
| --- | --- | --- |
| Fits the first round and the next one | 7,668 | 0 |
| **Fits the first round only** | 768 | **716** |
| **Fits the next round only** | 22,752 | **7,340** |

These numbers count small artificial trees. They say that both checks are needed, and not how often a real client would fit.

**A comparison with Agda.** For 60 random trees with two callers each, 460 equations hold by `refl`: both recorded rounds, both checks, the second caller's own machine after one and two rounds, and the restored states. Six accounts that are wrong in one respect were refused.

**Wrong definitions.** On a copy, four changes to `Rebase.agda` were each refused by a proof: a moved choice without the caller's decisions or without the search's own, the two sides in the other order, and a next round that opens one side only.

## 6. Trust and limits

All four modules are **verified core** ([Architecture](../ARCHITECTURE.md#agda-audit-classes-and-strictness)). There is no executable support. Each was checked as a root from no interface files, in a copy without the Cubical library, with exactly the options `--safe --cubical-compatible` and warnings as errors. There is no postulate and no new assumption.

- **Proofs:** section 3. **Model and finite checks:** sections 4 and 5. **Measurements:** none.
- **Finished rounds only.** A round that is paused inside has items pending, and they aren't in the record. `paused-copied` shows the danger. A record for them would need the same treatment as for what waits.
- **The recorder walks the tree by itself.** The landed machine doesn't collect questions. `first-state` and `next-state` tie the recorder's results to the machine's states, and CA16C's proofs tie its questions to the search. Collecting them inside the machine would need its own proof.
- **The record holds subtrees.** What waits can be large, as [CA17D](REPORT-CA17D.md) and [CA17C](REPORT-CA17C.md) discuss for the machine itself.
- **Decisions as lists only.** The trie and compressed stores aren't covered. There, putting the caller's decisions behind the search's own is a merge of two stores, and not one step.
- **Tree identity is assumed to be known.** How a client would recognise the same tree is CA13I's question.

## 7. Reproducing this

- The replay: `nix-shell agda/toolchain.nix --run 'python3 agda/ca18e/rounds.py'`, about half a minute. CI doesn't run it.
- The audit of the roots: `agda/caf2/run.sh roots` with `clients/CA18E/` and each of `Rebase.agda`, `Replay.agda`, `Machine.agda`, `Controls.agda`.
- The whole check: `CLEAP_AGDA_BASE=e246aad5c507151036597e348246ab60e8d795b5 agda/scripts/check.sh`. All eight parts and the audit of the roots passed on this baseline.
- The smallest witnesses: `later-b` for the next round and the copied path, `coin` for the next check alone.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.

## 8. Recommendation

1. **Keep any reuse private to one client**, as the review of CA16C says. This step gives no reason to change that.
2. **If a client reuses a round, let it restore the state and go on by itself.** That needs one check and no copy of the later rounds.
3. **Never store a waiting choice with the caller's path.** Store the search's own decisions.
4. **Key a record by tree, limit and questions**, and a later round also by its step and by the questions of all rounds before it.

No decision of Tim's is needed for this step to land.
