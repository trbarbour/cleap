# Report: step CA16C (a cache key taken from the search itself)

25 December 2026 · Claude for Timothy Barbour · Brief [CA16C](../TASK-AGDA-AFTER-559.md) · Review [after #559](../REVIEW-AGDA-AFTER-559.md) · Trace [`doc/trace/CA16C.md`](../trace/CA16C.md) · Baseline `699aec04` · Sources [`agda/clients/CA16C/`](../../agda/clients/CA16C), [`agda/test/refused/CA16C/`](../../agda/test/refused/CA16C), [`agda/ca16c/`](../../agda/ca16c)

## 1. Answer

**Yes. A full bounded run can report what it asked of the earlier decisions, and that report is a sufficient key.** Call the report its footprint: each key that the run looked up in the incoming state, with the answer, where "open" is an answer too. If a second state gives the same answers to those keys, the same tree at the same fuel gives the same ordered traces, the same spare fuel, the same status and the same footprint. This is proved for every finite tree in the verified core. The test reads only the old footprint and the new state.

**It accepts more than CA13I's test and never less.** Every key in the footprint is a key of the tree. In the review's enumeration, 11,340 of the 51,435 accepted pairs are refused when all keys of the tree must agree.

**Three things must not be left out:** the keys that were open, the keys asked for in branches that gave no answer, and everything after the first answer. Each omission has a small counterexample.

**I recommend no cache.** The test is cheap where much of the tree is skipped. Where every key is open, the footprint has as many entries as the run has choices, so the test before shortening saves no lookups. All costs here are counts of a model. Nothing was compiled or timed.

## 2. What is proved

| Statement | Name |
| --- | --- |
| The recording search returns exactly CA13I's traces | `Reuse.recorded-traces` |
| Its values and status are those of `Kics.Runtime.search` | `values` |
| **A state that fits the footprint has the same whole run, footprint included** | `fits→equal` |
| Conversely, equal footprints mean that the state fits | `equal→fits` |
| The same holds inside a run, after any decisions of its own | `same-walk` |
| Traces and outcome for the new state can be taken from the old run | `reuse-traces`, `reuse-search` |
| **The search can go on from them, whatever the continuation reads** | `reuse-then` |
| The Boolean test accepts exactly the states that fit | `test-sound`, `test-complete` |
| Dropping repetitions changes nothing | `once-sound`, `once-complete` |
| Every key of the footprint is in CA13I's `keys t` | `within-keys` |
| Whatever CA13I's test accepts, this one accepts | `agree→matches` |
| A run that stops at its first answer has a footprint that serves for that answer | `First.same-peek`, `peek-first` |
| The footprint is no longer than the number of choices visited | `Cost.test≤visits` |

**The run's own decisions are kept apart.** The search carries two lists: what it decided itself, and what was there before. A key found in the first makes no demand on the incoming state. The key was reported as open when the run decided it, so nothing is lost.

**An open key is reported before the fuel is looked at.** A cut choice at zero fuel therefore still reports its key.

## 3. Controls

| Case | What it shows | Name |
| --- | --- | --- |
| Decided branch: `a` is left, and `b` occurs only on the right | The footprint is `a` alone. A state with another `b` is accepted here and refused by CA13I's test | `skip-fits`, `skip-refused` |
| Open root at zero fuel | No answers and cut. With the root decided left: the answer 0, exhausted | `coin-asks`, `coin-elsewhere` |
| The test that forgets the open keys | It accepts that second state, so it is refuted | `forgetting-misses` |
| A key met again | Open before: reported once. Decided before: reported twice, and `once` keeps one | `again-open`, `again-decided` |
| Shadowed entries | Only the newest entry of a key counts | `shadowed-fits` |
| A failed branch | It asks for `b`. Deciding `b` turns cut into exhausted with the same answers | `failing-elsewhere`, `failing-refused` |
| A continuation that reads a key the run never asked for | It must be answered by the new state: 10 and 11. The old state gives 0 and 1 | `right-answers`, `stale-answers` |
| Footprint of the first answer | The first answer is kept, and the whole results differ (three answers against two) | `first-kept`, `one-answer-is-not-all` |
| Another tree or other fuel | The footprint can be the same though the result isn't | `other-tree`, `other-fuel` |

**The footprint isn't the least key.** If both sides of a choice are equal, a state that takes the other side is refused although its result is the same (`not-least`).

Five refused files each have an accepted twin before the refused line: `ForgottenMiss`, `FirstAnswer`, `FailedBranch`, `OtherFuel`, `StaleState`.

## 4. The enumeration

I reproduced the review's numbers twice, with programs that share no code: in Python by paths, with no search, and in Agda with CA13I's search, the footprint and the test. It covers all 885 trees of height two or less over failure, 0, 1 and two keys, all 81 pairs of states, and fuels 0, 1 and 2.

| | Review | Python | Agda |
| --- | ---: | ---: | ---: |
| Ordered comparisons | 215,055 | 215,055 | 215,055 |
| Accepted by the footprint | 51,435 | 51,435 | 51,435 |
| Of these, refused if all keys of the tree must agree | 11,340 | 11,340 | 11,340 |
| Of the accepted, with other traces or another status | 0 | 0 | 0 |
| Wrongly accepted without the open keys | 40,544 | 40,544 | 40,544 |
| Wrongly accepted from the first answer's footprint | | 1,472 | 1,472 |
| Wrongly accepted from the ways to answers only | | 45,360 | |

No pair was accepted by all keys and refused by the footprint, as `agree→matches` says.

Agda also computes 240 equations about 60 random trees with up to four keys and height four: the whole run, the shortened footprint, the test on five other states, and the costs. The samples contain each case that the brief names. Four accounts that are wrong in one respect were refused: open keys left out, failed branches left out, the run's own decisions reported, and the choice at the end of the fuel left out.

## 5. Costs

| Case, with fuel 8 | Keys in the tree | Choices visited | Footprint | Without repetition | Comparisons for that | Traces kept | Decisions held in them |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `skipping 4`, root decided left | 16 | 1 | 1 | 1 | 0 | 1 | 0 |
| `skipping 7`, root decided left | 128 | 1 | 1 | 1 | 0 | 1 | 0 |
| `levels 4`, all open | 15 | 15 | 15 | 4 | 29 | 16 | 64 |
| `levels 7`, all open | 127 | 127 | 127 | 7 | 543 | 128 | 896 |

- **Recording.** Each visited choice looks in the run's own list, and then in the incoming one if the key isn't there. That can be two lookups in place of one, over the same entries in all. Each incoming lookup adds an entry. Joining two sides also copies the left side's entries, which the table doesn't count. An accumulator would avoid the copy and wasn't built.
- **Testing.** One lookup in the new state for each entry, at most, and it stops at the first difference. A test that succeeds never asks more than the new run visits. A test that fails is lost work, and the search still has to run.
- **Shortening** pays only if the run is tested several times.
- **Finding an entry is harder than in CA13I.** There, all entries of a tree are compared on the same keys. Here each old run has its own keys, so a table must test its entries one by one or be arranged as a tree of questions. I built neither.
- **Keeping traces** costs the most in `levels`: 896 decisions for 128 answers, counting each trace by itself. Shared ends of the lists would lower this.

## 6. What the hybrid search would need

The reference here is the plain depth-first search at a fixed limit. The hybrid search of step CA14G raises a price limit step by step. A choice that it meets at the limit is kept and opened later. This section is argued and not proved, because CA14G hadn't landed at this step's base.

- **One round's answers** depend on the footprint of that round, with the open keys at the limit included. That is the same demand as at zero fuel here.
- **A round's result is more than its answers.** Its waiting subtrees belong to it, each with the run's own decisions on the way there and its price. A cache that keeps only the answers can't go on to the next round.
- **Opening a waiting subtree asks for more.** The footprint of the first rounds says nothing about it. The later round must add its own questions, and a state must fit all footprints up to the round that is reused.
- **`same-walk` has the form that this needs**, since it allows any decisions of the run's own at the start. It is stated for the fixed-limit search, so the hybrid needs its own proof.
- **A state may fit the early rounds and not the later ones.** Those early rounds can still be reused, and the subtrees then opened in the new state.

## 7. Trust and limits

All five modules are **verified core** ([Architecture](../ARCHITECTURE.md#agda-audit-classes-and-strictness)). There is no executable support, and none reaches `Agda.Builtin.Strict`. Each was checked as a root from no interface files, in a copy without the Cubical library. Each has exactly the options `--safe --cubical-compatible`, with warnings as errors. There is no postulate and no new assumption. The modules that the script writes are tests outside both classes.

| Root | Our modules reached | Builtin modules |
| --- | ---: | ---: |
| `Footprint` | 11 | 8 |
| `Reuse`, `Cost` | 12 | 8 |
| `First` | 13 | 8 |
| `Controls` | 15 | 8 |

- **Proofs:** section 2, for every finite tree, fuel and pair of states. **Model tests:** sections 3 and 4. **Counts of a model:** section 5.
- **The tree and the fuel are fixed.** They stay in the key.
- **A full run only.** Whoever reads part of a lazy result has part of its footprint. The footprint may be used as a key only after the run has ended.
- **The store is `Runtime`'s list.** Another store needs its agreement proof first.
- **Outstanding:** compiled time, live memory, and the cost of the footprint for a consumer that is lazy.

## 8. Reproducing this

- The replay: `nix-shell agda/toolchain.nix --run 'python3 agda/ca16c/footprint.py'`, about two minutes. CI doesn't run it. With `count` it runs the enumeration alone.
- The audit of the roots: `agda/caf2/run.sh roots` with `clients/CA16C/` and each of `Footprint.agda`, `Reuse.agda`, `First.agda`, `Cost.agda`, `Controls.agda`.
- The whole pilot check: `agda/scripts/check.sh`.
- The smallest witness: `Controls.skip-reused`. The control beside it: `Controls.coin-elsewhere`.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.

## 9. Recommendation

1. **Accept the rule:** the tree's identity, the fuel, and the answers to the keys that a full run asked for, open keys included.
2. **Add no cache to shared code.** It would be worth a trial only for a client that meets one large subtree often and skips most of it. No landed client has been shown to do that.
3. **Never take the footprint of an unfinished run as the key of a full result.**
4. **Before any use with the hybrid search,** prove the rule for one round together with its waiting subtrees.

No decision of Tim's is needed for this step to land.
