# Report: step CA11J (the shared Agda changes, and what is left to decide)

24 to 26 December 2026 · Claude for Timothy Barbour · Sources: [the brief of the joint review](../TASK-AGDA-AFTER-474.md), [the review through #488](../REVIEW-AGDA-THROUGH-488.md), [the review through #553](../REVIEW-AGDA-THROUGH-553.md), [the review after #564](../REVIEW-AGDA-AFTER-564.md) · Trace [CA11J](../trace/CA11J.md) · Sources [`agda/clients/CA11J/`](../../agda/clients/CA11J)

## 1. Answer

**Nothing that runs by default has changed.** The list of decisions and today's strict `join` are still the reference and the default. A client can now name another store and another `join`, and Agda proves that it gets the same answers, in the same order, with the same status and the same certificate.

**A client can also name a third search, by rounds** (Tim's decision of 25 December). It goes depth first up to a limit, keeps what it left, and raises the limit by one. So it finds a cheap answer beside a huge tree that only fails. It has an order of its own and the same certificate. Section 6 describes it.

**The search by rounds can report its work** (Tim's decision of 26 December). Each reply says how many transitions it made. A client that adds them up can put its search away, keep one number, and resume later on either store. Section 6 has this too.

**And it can take the answers as a stream** that ends with its status (Tim's decision of the same day). That is for a client that reads every answer and wants the status last. Section 7 describes it.

**The runtime's `join` stays strict.** Tim agreed on 24 December that it should wait. CA13A then found that the waiting one can take memory that grows with the square of the number of answers. Astra's review through #553 advised to keep the strict one, and Tim accepted that the same day, "so long as we know it is safe". Section 4 has the evidence. In short: the strict `join` returns the same outcome (proved), and every search ends (by Agda's termination check). On paths of a million choices neither `join` ran out of stack or memory. **But a strict search always does all of its work**, so a client that wants only a first answer from a very large search should name the waiting `join`.

## 2. The decision table

| Subject | State after these changes | Gain | Cost | Recommendation | To go back |
| --- | --- | --- | --- | --- | --- |
| **Interface.** The smaller certificate `Answers`, in modules apart from the search | In use. `check.sh` refuses a search below it | A client reads answers without the search or the bridge | One more record to keep up to date, `interface-imports.txt` | Keep | Revert change 2. Clients' imports still hold |
| **Join.** The runtime's own | Strict, as before | | | **Decided by Tim: it stays strict**, on the evidence in section 4. This replaces the earlier plan | Nothing to do |
| **Join.** The waiting one, by name | `CA11J.Engines` | First answer of `triangle 128` with 0.13 MB allocated and not 21. After a cheap cut the status in 5 ms and not 84 | All answers and then the status: 88 MB and not 36 with 2^18 answers; on a chain to the left 48 MB and not 0.4 with 2,000 choices | Offer it for a first answer, or for the status alone (the review agrees) | The client names `reference` |
| **Stream** that ends with its status (CA13A) | By name: `CA11J.Streams`, with any store | All answers and then the status with 0.04 MB on a full tree with 2^18 answers, and not 36. `triangle 128`: 1.0 MB and not 10.6 | The status alone needs the whole search. One more interface to maintain | **Decided by Tim on 25 December: offered by name**, beside the outcome. The review advises the same | Remove the module. Nothing else uses it |
| **Store.** Compressed paths | By name | `upTo 1500` in 164 ms and not 6,176. Never much slower than the list on generated programs | A module of about 100 lines and its proofs. Up to 15% slower than the plain trie on some shapes | Use it where speed matters. The list stays the reference | The client names `list` |
| **Store.** The plain trie | By name, for comparison | | Twice as slow as the list for a few choices very deep in calls | Keep it for comparison only | |
| **Search by rounds** (CA14G's `Keep`) | By name: `CA11J.Rounds`. The first limit is its setting | An answer of price 16 beside trees of 2^40 leaves in 0.16 s. Depth first had none after 20 s, already at price 3 (CA14G). `triangle 96` takes as long as depth first | Where all answers are deep, the first one comes late or never. What waits is kept, up to 2^n subtrees at limit n. An order of its own | **Decided by Tim: offered by name.** Depth first stays the default. Restarting isn't offered | Remove the module. Nothing else uses it |
| **Store for the search by rounds.** Compressed paths (CA17D) | By name: `CA11J.RoundsStores`. The list stays the reference | `triangle 96`, one answer at a time: 18 ms and not 112. Paths of 1,010 choices: 0.12 s and not 6.8 | **20.8 MB and not 0.4** where 512 paths of 1,000 choices wait and their keys begin one another. Slower where many short paths wait: 32 ms and not 22 | **Decided by Tim on 25 December: offered by name.** Nothing switches by itself | The client names `list` |
| **Steps of the search by rounds** (CA20I, CA21A) | By name: `CA11J.RoundsCounted`, with either store | Each reply says how many transitions it made. Their sum alone resumes the search, on either store | 22 to 26 bytes more for each transition. One very large request on the list took 442 ms and not 394 ([CA21A](REPORT-CA21A.md)). Resuming makes the saved transitions again | **Decided by Tim on 26 December: the shared session reports its steps.** `more` stays as it was | The client takes `more-in` |
| **CI gate.** The audit in two classes | On main since 25 December (#568) | A new module without a class, or a proof that reaches executable support, fails in CI | An eighth Agda job of about 6 to 9 minutes, and one line for each new module | Done, as agreed | Revert its PR. The other seven parts are untouched |

The figures are from [CA11B](REPORT-CA11B.md), [CA11C](REPORT-CA11C.md) and [CA13A](REPORT-CA13A.md) (sections 4 and 5), and the first allocation from `ca11j/engines.py`. The times are medians on shared machines and can't be compared across reports.

## 3. What is left for Tim

Nothing. All choices in the table are made. No default engine, pin or foundational policy changes with this step.

## 4. Is the strict `join` a safe default?

**Results: proved.** `CA10C.Postponed.same-search` says that the waiting search returns what `Kics.Runtime.search` returns, for every finite tree, every fuel and every set of earlier decisions. That is the runtime's own search with its own `join`, and no copy. Both return one ordered list of answers and one status, so order, repeated answers and cuts agree too. `CA10J.Agreement.one-outcome` and `CA11J.Certified.as-runtime` extend this to the other stores.

**Termination: from Agda's check, with no separate theorem.** `Tree` is an inductive type, so each tree is finite, and `search` recurses on a part of the tree. Agda accepts it with `--safe`, which allows no exception to its termination check. So with either `join` each search ends, at any fuel, and there is none that only the waiting one finishes. CA10E's `finishes` adds that some fuel is enough for each tree. How long a search takes is another matter: up to 2^fuel paths.

**Stack and memory: measured** with `agda/ca11j/deep.py`. The stack is the smallest limit, among powers of two, under which the run finishes.

| Tree, request | Strict: most live data, stack | Waiting: most live data, stack |
| --- | --- | --- |
| A million choices to the right: all answers, then the status | 117 MB, 32 MB | 177 MB, 1 MB |
| The same, first answer | 115 MB, 32 MB, in 3.9 s | 0.1 MB, 1 MB, at once |
| A million choices to the left: status | 496 MB, 64 MB | 493 MB, 32 MB |
| The same, first answer | 496 MB, 64 MB | 846 MB, 32 MB |
| A million failures on the way, to the left: the answer, then the status | 496 MB, 64 MB | 583 MB, 32 MB |
| 10,000 choices to the left: all answers, then the status | **1.2 MB**, 1 MB | **832 MB**, 1 MB |
| Full tree, 2^20 answers: status | 120 MB, 1 MB | 0.1 MB, 1 MB |
| Full tree, 2^40 answers: first answer | **Stopped after 30 s** | 0.1 MB, at once |

- **Stack:** the strict `join` needs up to about 64 bytes for each open choice on the path. GHC's own limit is 80% of the machine's memory, so memory runs out first.
- **Fuel:** a fuel of 10^12 where 10,000 is enough costs nothing.
- **The runtime's own search** was run to 10,000 choices, and behaves as its copy does. The million was reached with the plain trie, since the list would need hours there with either `join`.

**What the strict `join` does cost.** It finishes the whole search, and holds all answers, before the client sees the first. A first answer from a very large search may therefore never arrive in practice, and a request for the status alone holds memory in proportion to the answers. The waiting `join` avoids both and has the worse case above. Neither is better everywhere.

**What is assumed.** Agda's checker, its GHC backend, GHC and its runtime system. That compiled code uses little enough stack and memory is seen on these shapes, and not proved. Input that enters through foreign code could break the finiteness of trees. No client in the study does that.

## 5. What the shared examples now catch

The library had no call with three arguments, no binding that is read across another one, and no nested bindings of plain parameters. Four faults in the generator or its reader therefore passed everything that the library checks. Each is now refused by the library's own evidence:

| Fault | Found by | Shared example | Refused in |
| --- | --- | --- | --- |
| Colliding supplies from the third argument on | CA12F | `slotted` | `Coverage` |
| Two arguments exchanged in a call of three | CA12F | `slotted` | `Coverage` |
| A use of the outer variable read as the inner one | CA12H | `outerOfTwo` | `Agreement` |
| A binding of a parameter replaced by the parameter, in the wrong place | CA13F | `rebound` | `Agreement` |

A fault that the generator and the source reader make alike can only be found by a source term written by hand. So each new form of the source language should come with one, for each kind of binder.

## 6. The search by rounds

**How a client uses it.** `by-rounds first t` opens a session. `more (k answers-within quota) s` returns the next `k` answers and the session that is left. There are fewer answers if nothing is left, or if the search has made `quota` transitions. With `first` at 0 the cheapest answers come first. With a high limit the order is depth first. The step from one limit to the next is always one.

**Three numbers, three meanings.** The first limit sets the order, `k` is a number of answers, and the quota is a number of transitions. None of them is a time. With a quota of 0 a request does nothing, however often it is made.

**`exhausted` and `cut`.** `exhausted` means that no subtree is left, so the client has every answer. `cut` means only that a subtree is left. It may hold nothing but failures, so a client can have every answer and still read `cut`. One more request then finds out. `CA11J.RoundsControls.complete-but-cut` is an example with a single answer.

**Which sessions this is about.** A session that began with `by-rounds` and went from one request to the next. The fields of `Session` are public, so a client can also build one, or go back to an old one. Such a session is well typed, and nothing is proved about it.

**What is proved**, in `CA11J.RoundsCertified`, for every linked program, every first limit and any list of requests:

| Statement | Name |
| --- | --- |
| What was given so far has the certificate `Answers`, as every engine's outcome has. Nothing is made up or given twice, and after `exhausted` nothing is missing | `answers-by-rounds` |
| Each answer given has its place in a finished run of any engine, with the same source derivation; and the other way once nothing is left | `to-engine`, `from-engine`, `same-bag` |
| A request returns exactly k answers, or the state to which the whole quota leads | `as-asked` |
| For any price there is a limit at least as high, up to which every answer is found after the transitions of one search with that limit, and one for each new round | `in-reach` |

**It isn't an `Engine`.** Engines are proved to return one list, and this search doesn't. An engine's fuel says how deep it may go. A quota says how long it may work. If both were one type, a client could give the one for the other.

**A cost that the types didn't show.** In the first version a compiled client ran each request three times. Agda unfolds what stands in a `with`, and a record becomes its fields there, so the search was copied to each place that used a part of the result. All results were right. The count of comparisons on `triangle 96` was exactly three times that of the depth-first search. `more` is now opaque, so Agda can't unfold it, and `ca11j/engines.py` now counts the transitions of the compiled program with GHC's profiler. A request that needs 2,047 makes 2,047, whether its client uses the answers, the session or both. The same client with a copy of `more` that isn't opaque makes 6,141. The limit of 600 bytes for each transition (473 now, 1,113 before) stays as an alarm on one workload. **Any search that returns a record can meet this**, so measure a compiled client and not only the search.

**How a client should use a result: match on it, or pass it to a function.** Don't name it with `let` or `where` and then use both parts. Agda replaces such a name by the request itself, so the search is there twice, and `opaque` doesn't prevent that. The results stay right. CA17F found this, and `ca11j/engines.py` now has such a client: 4,094 transitions for 2,047. GHC's optimiser happens to merge the two there, and in other clients it doesn't, so the count is made in a build without it. `CA14G.Demand.requests` has the same fault in its text. It is a specification, and programs use `serve`.

**A choice of store** (Tim's decision of 25 December, on [CA17D](REPORT-CA17D.md)). `CA11J.RoundsStores` has the same search with either store: `by-rounds-in s first t`, `more-in s`, `serve-in s`, where `s` is `list` or `compressed`. The store is part of a session's type, so Agda refuses to continue a session with the other one (`test/refused/CA11J/OtherStore`). `CA11J.Rounds` is unchanged and keeps the list.

`CA11J.RoundsStoresCertified` proves, for every tree, first limit and list of requests:

| Statement | Name |
| --- | --- |
| Each reply has the same answers in the same order, and the same status after it | `same-replies`, `same-given` |
| What was served is a beginning of the list that CA17A's law gives, and all of it at the end | `served-prefix-in`, `served-complete-in` |
| The certificate `Answers`, and the maps to and from an engine's answers | `answers-by-rounds-in`, `to-engine-in`, `from-engine-in` |

**When to take which.** Compressed paths are for paths of more than some ten choices. They cost memory when many deep paths wait at once and their keys begin one another, as the keys of generated programs do: about 40 bytes for each path that waits and each choice on it. The list shares what two paths have in common, and a trie copies the way to each new key. If the keys soon part, the same tree takes 0.5 MB. The list is also better when many short paths wait. One run each through this interface, all answers in one request (`ca11j/engines.py`):

| Tree | List | Compressed |
| --- | --- | --- |
| `triangle 96` | 120 ms, 4.7 MB live | 43 ms, 5.1 MB |
| 1,024 paths of 410 choices, each key begins the next | 1,189 ms, 0.3 MB | 59 ms, **8.5 MB** |

**The work reported** (Tim's decision of 26 December, on [CA22M](https://github.com/trbarbour/cleap/pull/799)). `CA11J.RoundsCounted` has the same requests with a number in each reply:

- `more-counted-in s r x` gives `answers-in`, `left-in` and `transitions-in`. The first two are the reply of `more-in`.
- `resume-at s first t T` gives the session after `T` transitions, from the tree and the first limit.
- `counting-version` is 1. Whoever stores a number stores this too, and refuses a number that has another.

`CA11J.RoundsCountedCertified` has, for every tree, first limit and list of requests:

| Statement | Name |
| --- | --- |
| Answers and session are those of `more-in` and `serve-in` | `same-reply-in`, `same-replies-in` |
| Both stores report the same numbers, and the numbers add up | `same-numbers`, `same-next`, `adds-up-in` |
| The sum of a history's numbers brings either store to where every later reply is the one after that history | `resumes` |
| Every later number is the same too, so a client can save again | `resumes-counting` |
| Resuming makes as many transitions as were saved | `costs` |

`ca11j/counted.py` compared 725 runs of the compiled client with a model. GHC counted 511 transitions for 13 requests with the number and 511 without, on either store. A client that kept only the sum made 5,131 for the same 13 replies: each of its requests begins by making the saved ones again. So keep the session while its memory can be afforded, and the sum for a long wait or a restart.

Three things are the client's to look after:

- **Add the transitions, never the quotas.** A sum of quotas skips answers (`from-the-quota`, `FromTheQuota`).
- **A number belongs to its tree, first limit and version.** Nothing in it says which.
- **`resume-at` refuses no number.** One that is too large gives a search that is over. A number from outside needs CA22M's client, which checks it in calls of limited size.

## 7. The stream of answers

**How a client uses it.** `stream-by store fuel t` gives the answers one at a time, and the status where they end. `fold` makes a summary of all answers with the status, in one pass. `take k` gives at most k answers, and a status only if it saw the end. `final` gives the status alone, at the cost of the whole search.

**What is proved**, in `CA11J.StreamsCertified`, for every store, every tree and every fuel, also after a cut:

| Statement | Name |
| --- | --- |
| The stream is the same with each store, constructor by constructor | `one-stream` |
| It holds what every engine returns: the same answers in the same order, and the status | `holds-any` |
| What `fold`, `take` and `final` give, in terms of any engine's outcome; and a status from `take` means that nothing was left out | `fold-is`, `take-is`, `final-is`, `take-whole` |
| It has the certificate `Answers`, and each answer keeps its source derivation on the way to an engine's list and back | `answers-of-stream`, `stream-to-engine`, `engine-to-stream` |

**New here is the store.** CA13A had the list only. `Walk` takes any store, and `Agree` proves it equal to CA13A's walk if the stores agree at the start and after each decision. So the plain trie and compressed paths needed no search proof of their own.

**Memory**, most live data in MB with compressed paths, every answer read and then the status (`ca11j/engines.py`):

| Program | Strict | Waiting | Stream |
| --- | ---: | ---: | ---: |
| `triangle 128` | 10.6 | 2.5 | **1.0** |
| `upTo 600` | 4.5 | 0.21 | **0.12** |

**The client must read the answers.** When a client only counted the 33,153 answers of `triangle 256`, the stream held 43 MB, about as much as the engines. An answer that nobody reads leaves its computation behind in the generated tree, as CA13A saw when only the status was asked for. With each number read it held 3.8 MB, against 76 for the strict search.

## 8. Limits

- `Search.Programs` still uses the reference. An engine is chosen in `CA11J.Engines`, by clients of the study.
- Memory figures are seen at collections and are lower bounds.
- The types can't say which `join` waits, since all are equal by `refl`. `ca11j/engines.py` and `ca11j/frozen.py` compare what is allocated.
- A call inside a derived recursion step still takes at most two arguments (CA12E). Adopting its rules is a change of its own.
- That a compiled request does no more work than its transitions is counted on one shape and measured on another, and not proved.
- A new round counts as one transition, however many subtrees wait. So a quota doesn't bound the time of a request. The review of 25 December proposes to make this step interruptible, as a trial (CA17B).
- **Compressed paths can cost memory quadratic in the depth.** If a program's recursive call stands on the left of its choice, each waiting right side holds its own copy of the decisions: 80 MB at 2,000 choices, against 0.4 with the list. This holds for the engines and the stream alike, and for the search by rounds in the way that section 6 describes. They are still much faster there, 0.4 seconds against 14. `upTo` and `triangle` don't have it ([CA16A](REPORT-CA16A.md)).
- The order of the answers by rounds is proved in CA17A (`CA17A.Served.served-prefix`; [report](REPORT-CA17A.md)): sorted by the larger of the first limit and the price, ties from left to right, and a beginning of that list when the client stops early. It holds for a session that keeps its first limit.
- Before the search by rounds is used outside the study, hide the constructor of `Session`, or give a session together with a checked history, as the review advises. In the study it stays public, so that the proofs and controls can name a state.
