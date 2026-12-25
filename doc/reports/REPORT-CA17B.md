# Report: step CA17B (a step to the next limit that can pause)

25 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-ROUNDS.md`](../TASK-AGDA-ROUNDS.md), CA17B · Trace [`doc/trace/CA17B.md`](../trace/CA17B.md) · Base `8aa4ec4` · Sources [`agda/clients/CA17B/`](../../agda/clients/CA17B), [`agda/test/refused/CA17B/`](../../agda/test/refused/CA17B), [`agda/ca17b/`](../../agda/ca17b)

## 1. Answer

**The hybrid search can pause in the middle of the step from one limit to the next, at no cost to its results.** Each transition opens at most one waiting choice. However the client pauses, and whether or not it takes its answers out there, the round that follows is CA14G's: the same answers in the same order, the same status, and the same state.

**It costs more transitions, at most twice as many.** A raise with m waiting choices takes m + 1 transitions instead of 1. So the same quota can return fewer answers than before, and a client that wants the old chunks needs a longer one.

**The work isn't put off to a later transition.** Agda accepts the result of each transition for lists of which nothing is known. In the compiled program each transition of a raise of 1,000 choices evaluated at most one of them. CA14G's raise evaluated all 1,000 in one.

**Recommendation:** use it in place of `Keep.opened` for a client that has to stay responsive, once such a client exists. A client that always runs a round to its end gains nothing from it.

## 2. The machine

[`Machine`](../../agda/clients/CA17B/Machine.agda) has two kinds of state.

| State | Contents |
| --- | --- |
| `searching vs k ws` | CA14G's state: the answers held, the items of this round, and the choices that wait |
| `opening g vs ws i k` | The answers held, the choices that are untouched, and the items `i ∷ k` that are ready, with fuel g |

`raise` opens the first choice. Each later transition opens one more, and a last one hands the items over to the round. The transitions inside a round are CA14G's own `Keep.advance`.

- **Order.** CA14G stores the choices that wait with the last one first. So the items become ready from right to left, and the leftmost one is known only at the end. Until then no item is searched and no answer is returned (`quiet`).
- **What a client sees.** The phase is `preparing`, which is neither the end of a round nor `exhausted`.
- **One limit for one raise.** The fuel is part of the state. A growth of the limit can't change it halfway.
- **No empty opening.** The type requires at least one ready item, so an opening always leads to a round with work. If nothing waits, `raise` does nothing.

## 3. What is proved

All of this holds for every tree, any earlier decisions, any quotas and any growth of the limit.

| Statement | Name |
| --- | --- |
| The invariant. In storage order, what is done is the first part of what waited; its sides are ready, from left to right | `Midway`, `begins`, `goes-on` |
| What is untouched and what is ready are together the whole new round | `whole` |
| Finishing in thought what is half open gives CA14G's state, and no transition of the opening changes that | `closed`, `step-closed`, `raise-closed` |
| q transitions here are q − d of CA14G's, where d is what the opening still needs | `resume-closed` |
| The raise and m + r transitions, with a pause anywhere, reach the state of CA14G's raise and r transitions | `raised`, `interrupted` |
| If the answers are taken out at the pause, the two chunks are together the one without a pause, and the same work is left | `taken`, `same-rest` |
| Any list of rounds, each with a pause and a collection anywhere, gives the rounds of CA14G's `keeping` and `repeating` | `same-as-kept`, `same-as-repeated` |
| Any list of requests gives, chunk for chunk, what CA14G gives for the same requests with smaller quotas | `same-chunks` |
| Each derivation is behind one answer given, one held or one subtree left, also in the middle of a raise. When the search says `exhausted` the client has every answer once | `accounted`, `complete` |
| A quota that is long enough gives CA14G's chunk and state | `ask-stretched` |

`accounted` and `complete` are CA14G's theorems, carried over by `same-chunks`.

## 4. Transition counts

| Count | Value | Name |
| --- | --- | --- |
| Choices opened by one transition | At most 1 | `one-choice`, `first-choice`, `no-choice` |
| A raise of m choices, after the `raise` itself | Exactly m transitions | `not-yet`, `then` |
| The same in `tick` and `ask`, where the raise counts too | m + 1, before 1 | `price` |
| Twice the untouched choices and the ready items | Always 2m | `step-weight`, `opened-length` |
| From this search to CA14G's | `converted`: the opening's transitions after its first don't count | `ticks-closed`, `ask-closed` |
| From CA14G's to this one | `stretched`, at most 2r for r transitions from the start | `ticks-stretched`, `stretched≤` |

The factor of 2 holds because each choice that waits was put off by a transition of its own, and is opened once. It is nearly reached right after a raise: 132 against 69 on a complete tree of height 6. When all of that tree is found it is 196 against 133.

All answers up to a price f are still found within a bound: at most twice the transitions of a search with some limit m ≥ f, and two for each new round (`in-reach`).

**An example of an equal quota.** With 11 transitions CA14G's search returns the first answer of `Controls.leaves`. This one returns none with 11, and that answer with 18, since three raises opened seven choices.

## 5. Is the work only put off?

A lazy program can seem to do little in each transition and leave the traversal to the next. A mutant shows it: [`Late`](../../agda/clients/CA17B/Late.agda) counts m transitions and opens everything in the last. It returns the same results after the same counts, so no test of results can find it. Two checks do.

**In Agda.** `one-choice` and `no-choice` hold by computation when the rest of the list and the ready items are variables. The right side has them unchanged and no function waits for them. So neither this transition nor a later one has work that grows with their length. The same claim about `Late` and about `Keep.raise` is refused.

**In the compiled program.** Each list cell leaves a line when it is first evaluated, and after each transition only the phase is asked for.

| Raise of 1,000 choices | Most choices evaluated in one transition |
| --- | ---: |
| In steps | 1 |
| CA14G's | 1,000 |
| `Late` | 1,000 |

This is a count from the pinned compiler, for lists of 0, 1, 2 and 1,000 choices. It isn't a proof about compiled programs.

## 6. Negative controls

- **Wrong openings** in `Controls`: items put behind what is ready (`behind-reorders`), the two decisions exchanged (`crossed-invents`), and items searched before all are in their places (`hasty-gives`: 5 comes first, and 1 has to).
- **Refused by Agda,** each beside a twin that is accepted: `LooksAhead` and `OldRaise` (section 5), `SameQuota` (the old quota doesn't reach the old state), `EarlyEnd` (`complete` in the middle of a raise).
- **Cases by hand:** none, one and four waiting choices, equal values in different subtrees, a pause at each place including the one after the last choice, sides that all fail, an answer held before the raise, a second raise during the first, and a limit that doubles.

## 7. Limits

- **A transition isn't a unit of time.** It may compute a subtree, which can take any time, and it looks up a key in a list of decisions, which grows with the depth.
- **A collection isn't bounded.** Taking out the answers walks along all that are held, as before.
- **The first answer after a raise comes later in transitions,** by up to the number of choices that wait. Storing them so that the leftmost can be taken first would avoid that. The brief fixes the present storage.
- **Memory** wasn't measured. A half-open raise holds between m and 2m entries, CA14G's 2m.
- **No timings** were taken, and none are claimed.
- **Other changes need their own proof.** Switching to a restart in the middle of a raise (CA17C is for whole rounds) and compressed decisions (CA17D) aren't covered.

## 8. Reproducing this

- Counts of the compiled program, one minute: `nix-shell agda/toolchain.nix --run 'python3 agda/ca17b/run.py check'`
- The audit of the roots: `agda/caf2/run.sh roots $(cat agda/ca17b/roots.txt)`
- The study's whole check: `CLEAP_AGDA_BASE=8aa4ec432e3293efcbafcf96b9b49d281f0ff539 agda/scripts/check.sh` passes in all eight parts, the audit of the roots included
