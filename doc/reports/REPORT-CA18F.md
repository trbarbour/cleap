# Report: step CA18F (pause while a compressed store is being reopened)

25 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA18.md`](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-CA18.md), CA18F · Trace [`doc/trace/CA18F.md`](../trace/CA18F.md) · Base `e246aad` · Sources [`agda/clients/CA18F/`](../../agda/clients/CA18F), [`agda/test/refused/CA18F/`](../../agda/test/refused/CA18F)

## 1. Answer

**Yes. A search with compressed stores can pause while its waiting choices are being reopened, and a client can't tell it from the search with lists.** If both get the same requests with the same numbers of microsteps, every reply is equal: the same answers with the same labels in the same order, and the same phase (`same-replies`, `same-labelled`). This holds for every tree, starting limit, growth of the limit and list of requests, wherever a request ends.

**Compared with the older compressed search, equal numbers do not give equal replies.** That one reopens everything in one transition. Its quota must be translated, and the choices that already wait at the beginning must be counted: r transitions there are at most 2r microsteps here, **plus one for each choice that waits at the beginning** (`stretched≤`). With the translated quota the answers are the same (`ask-stretched`, `same-chunks`).

All of it is in the verified core. Nothing was compiled or timed.

## 2. The machine

CA17B's machine with CA17D's stores. A choice that waits holds one trie, the decisions of its own path. When it is transferred, both sides get a trie of their own, made from that one.

| State | Content |
| --- | --- |
| `searching vs k ws` | CA17D's state: answers held, ready items, waiting choices |
| `opening g vs ws i k` | Between two rounds: untouched choices `ws`, and the ready items `i ∷ k` of those already transferred, each with fuel `g` |

One microstep is one transition of a round, or the transfer of one choice, or the change from the last transfer to the round. The transitions of a round are CA17D's own function, and `at` and `put` are CA11C's.

| Module | Content |
| --- | --- |
| `Machine` | What runs. No proof |
| `Replies` | A client of any search, and when two searches give it equal replies |
| `Same` | Tries against lists at equal numbers of microsteps |
| `Parts` | Remaining choices, transferred choices and what is ready |
| `Atomic` | Against the older compressed search, with translated quotas |
| `Labels` | Answers marked with their branches |
| `Controls` | Closed cases and wrong ways |

## 3. What is proved

**Tries against lists, equal numbers of microsteps:**

| Statement | Name |
| --- | --- |
| Each operation keeps the correspondence: one microstep, the raise, any number of them, a request, taking the answers out | `step-alike`, `raise-alike`, `resume-alike`, `ask-alike`, `without-alike` |
| **Every reply is equal, with its phase**, for any list of requests from corresponding states | `same-replies` |
| All searches that begin at a root correspond | `root-alike`, `from-root` |
| **The same with each answer labelled by its branches**, and removing the labels gives the replies of the tree | `same-labelled`, `unlabelled` |

**The invariant within a transfer.** After the raise and p more microsteps, with p less than the number of choices (`at-pause`):

- the original waiting choices are the transferred ones followed by the remaining ones, in both machines, and p + 1 are transferred;
- what is ready is exactly what opening the transferred ones alone gives (`placed`);
- transferred, remaining and ready parts each correspond to their counterparts, where two stores correspond if they agree on **every** key (`transferred∼`, `remaining∼`, `ready∼`);
- opening the remaining ones gives the whole new round of the older raise (`whole`), and no answer was added.

**Against the older compressed search.** These need no correspondence and hold for any stores, except the bound, which holds for states that correspond to one with lists. All states reached from a root do.

| Statement | Name |
| --- | --- |
| A pause at any place in a raise with m waiting choices: m further microsteps make up for the one transition | `raised`, `interrupted`, `pause` |
| q microsteps are `converted q` older transitions, at most q | `ask-closed`, `converted≤` |
| A list of requests gives the older chunks for the translated requests | `same-chunks` |
| r older transitions are `stretched r` microsteps | `ask-stretched` |
| `stretched r` is at most 2r plus the number of choices that wait at the beginning | `stretched≤` |
| At every pause each derivation is behind one answer or one part of what is left, and behind no other | `accounted` |
| `exhausted` is said only at the true end | `complete` |
| No answer is out of reach | `in-reach` |

The phases of the two compressed searches can't agree at every pause, since the older one is never `preparing`. `same-chunks` therefore speaks of answers and of what is left.

## 4. Why equal numbers can disagree

The smallest case is one choice between two answers, from limit 0 (`smallest`). With 3 transitions the older search puts the choice off, reopens it and has an answer. Here 3 microsteps end just after the transfer, and the fourth finds the answer.

A larger case: `leaves` has seven choices and eight answers. From limit 0, the older search finds its first answer with 11 transitions. This one has none after 11 microsteps, and finds it with 18 (`same-number`, `translated`). In between, three raises transferred seven choices, and the older search counted 3 for them and this one 10.

**The initial length is needed already for a single transition.** With m choices waiting, a raise is 1 transition there and m + 1 microsteps here. So the bound without the last term, which says 2, is wrong from m = 2 on. The checked case has four (`first-raise`, `NoInitialLength` refused).

## 5. Controls

| Case | Name |
| --- | --- |
| Pause before the transfer; after 1, 2, 3 and 4 of four choices; just after it; later in the round. Eight equal answers, told apart by labels. Keys that share beginnings | `before`, `within`, `after` |
| Sizes of the untouched and the ready part at each pause | `transferred` |
| Two requests in a row, the first ending at each of these places; three requests, two of them in one transfer | `two`, `twice-within` |
| Nothing waits; sixteen wait; everything that waits fails | `none`, `many`, `only-failures` |

| Wrong way | What goes wrong |
| --- | --- |
| **The oldest choice first**, each still put before what is ready | The round runs from right to left. With equal values nothing is seen (`reversed-unseen`). The labels show it (`reversed-seen`, `OldestFirst` refused) |
| The parent's store for both sides | A key that was decided is open again, and answers appear that the tree doesn't have (`stale-invents`, `StaleStore` refused) |
| To begin the round while a choice is untouched | The first answer may still be in that choice (`EarlyRound` refused) |

The oldest choice first is right if each one goes behind those that are ready (`behind-is-right`). That could begin the round earlier, but it needs another shape for the ready items. It wasn't studied.

Five refused files, each with an accepted twin: `SameNumber`, `NoInitialLength`, `OldestFirst`, `StaleStore`, `EarlyRound`.

## 6. What a microstep doesn't bound

A microstep transfers one choice and doesn't look at the other choices or at the ready items (`one-choice`, by computation for unknown lists). But one microstep can still contain:

| Operation | Grows with |
| --- | --- |
| `put`, twice for a transferred choice and twice for one opened within a round | The length of the key and the path to it in the trie |
| `at`, once for each choice that is met | The same |
| The subtree of a pending item, when its first constructor is needed | The program. Nothing here limits it |
| Handing over a chunk (`onto`) | The number of answers held. It is counted by no microstep |

So the pause limits the number of choices per microstep, not the time. A client that needs a limit on time would also have to divide `put`, `at` and the program's own evaluation. In a compiled program, lazy evaluation can also put off the two `put`s until the next lookup in their stores.

## 7. Limits

- The older search has no reply with a phase to compare with, as said above.
- Labels are CA17A's words of branches. That they name each derivation once is `CA17A.Words.word-once`, and it wasn't proved again here.
- Growth is applied once for each raise, as in CA17B. Other policies weren't studied.
- No time or memory was measured. CA17D's measurements are of the older raise and don't carry over.

**For the shared code:** nothing is proposed, as the brief asks. If a client must stay responsive with compressed stores, `Machine` is the part to take over, and its quotas need the translation of section 3.

## 8. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=e246aad5c507151036597e348246ab60e8d795b5 agda/scripts/check.sh` | Passed, all eight parts, in 33 minutes. The five refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca18f/roots.txt)` | Passed. The seven modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3, for all cases. **Tested:** sections 4 and 5, by reduction inside Agda. **Read from the source, not proved:** the table of section 6. **Measured:** nothing.
