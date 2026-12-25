# Report: step CA19J (a page mark that can be stored)

25 December 2026 · Claude for Timothy Barbour · Brief [CA19J](../TASK-AGDA-CA19.md) · Trace [`doc/trace/CA19J.md`](../trace/CA19J.md) · Base `c353322ba229bb862f5ac0eda121e833d5f614bd` · Sources [`agda/clients/CA19J/`](../../agda/clients/CA19J), [`agda/test/refused/CA19J/`](../../agda/test/refused/CA19J)

## 1. Answer

**The first limit and the number of delivered answers fix which answers are still to come, and in which order.** They are the rest of CA17A's order after that number, with the same derivations. This is proved for every tree and every list of requests.

**They don't fix the next reply.** The search may already have worked through failures towards the next answer. Two clients with one mark can then get an answer and nothing for the same small quota.

**A third number does: the transitions spent.** With it, a single request from the beginning restores the exact session, and all later replies are the same. That replay repeats no more transitions than were spent. Today's session doesn't report this number, so a client has to keep its list of requests instead.

## 2. Three things to keep

| | What is stored | What it restores | Work repeated |
| --- | --- | --- | --- |
| Ordinal (`Mark`) | First limit, answers delivered | Which answers follow. The search may have to redo what came after the last answer | Up to the last answer |
| Exact continuation (`Checkpoint`) | The same, and transitions spent | The session itself, so every later reply | At most the transitions spent |
| Log | First limit and all requests | The session itself | The transitions spent |

All three need the same tree. None says how to write it down: that would be a format, which the brief excludes.

## 3. What is proved

For every tree, first limit and lists of requests. A *history* is a list of requests from the public start `by-rounds`. Names are in `CA19J.Marks` and `CA19J.Runs`.

| Statement | Name |
| --- | --- |
| After a history, whatever is served next is a beginning of `suffix`, with its derivations | `still-to-come` |
| After two histories with one mark, equal places of the next pages have one origin | `one-origin` |
| A history gives what the search has after `spent` transitions, and leaves the session of that moment | `serve-is` |
| `spent` is at most the sum of the quotas | `spent-within` |
| A request for one answer more than delivered, within `spent`, gives the same answers and leaves the same session as the whole history | `restored` |
| So all later requests get the same replies and leave the same session | `goes-on` |
| That request makes at most `spent` transitions | `repeated-within` |
| `locate` goes back to a mark within a quota. `at s`: the session `s` is that of a history with this mark. `beyond`: the mark is out of range | `located` |
| A mark of a history is in range, and is located by any quota that is at least what the history spent | `in-range`, `found-again` |

**Why one answer more.** A request stops as soon as it has the answers it asked for. If the replay asks for just the number delivered, it stops at the last of them, before the failures that the history had already passed. The one more can't be found within `spent`, so the replay goes on to the end.

## 4. Smallest separating example

The tree `deep` has the answers 2 and 1, at prices 1 and 3. The first limit is 1.

| History | Mark | Transitions | Next: 1 answer within 2 |
| --- | --- | --- | --- |
| 1 answer within 100 | 1, 1 | 3 | None |
| The same, then 1 answer within 3, which finds none | 1, 1 | 6 | 1 |

These are `one-mark`, `spent-here` and `two-replies`. The checkpoint `1, 1, 6` restores the second session (`goes-on-here`). Going back by the mark alone gives the first session (`by-the-mark`).

## 5. Controls

| Case asked for | Name | What it shows |
| --- | --- | --- |
| Quota 0 | `nothing-done`, `no-quota` | No session changes. The mark of the beginning is located, any other is `unfinished` |
| Failures before an answer | `nothing-yet`, `then-found` | After 5 transitions without an answer the mark is still that of the beginning. The checkpoint gets the answer with 4 more, and a new start doesn't |
| Equal values | `which-seven` | Of two answers 7, the mark says that the second is next. The value 7 can't |
| Another tree | `other-tree`, `same-values` | The bare numbers are also a mark there. Even the values can agree, with other derivations |
| Another first limit | `other-limit` | A client that got 3 with limit 1 and goes on with limit 2 gets 3 twice and never gets 1 |
| Out of range | `the-end`, `past-it`, `not-known` | Place 2 of two answers is the end, and place 3 is `beyond`, or `unfinished` when the quota is too small |
| Repeated work | `all-again`, `each-page` | Three answers read one at a time, each after a replay, repeat 3 and 5 transitions. The search itself needs 6 |

**Three refused files, each with an accepted twin:** `OneReply` (one mark taken for one next reply), `OtherTree` (a mark for one tree used with another) and `StopsEarly` (a replay that asks only for the number delivered).

## 6. Limits

- Finite trees, steps of one, sessions from `by-rounds`, and the runtime's list as store. The compressed stores aren't covered.
- The tree is an index of the types, so Agda refuses a mix-up inside a program. Once written down, nothing in the numbers says which query or version they belong to. The caller has to.
- `spent` is a specification here. To compute it one runs the search again.
- The work is counted in transitions. Nothing was compiled or timed.
- A client that replays before each page repeats all earlier work each time, so the total can grow with the square of the number of pages. A live session avoids this.
- For a mark out of range, no quota is given that is certain to say `beyond`.

## 7. Recommendation

1. Use the first limit and the count as the mark if the client needs the right next answers, and may wait for the same failures again.
2. If a client needs exact continuation without a live session, let the shared session report the transitions of each request. Then three numbers are enough, and no log has to be kept. This is a change to `CA11J.Rounds`, for its owners and the next design round.
3. Store the name and version of the query beside any mark.
4. Offer `locate`'s three results, so that a quota that ends isn't taken for a wrong mark.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca19j/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base c353322ba229bb862f5ac0eda121e833d5f614bd`
- `CLEAP_AGDA_BASE=c353322ba229bb862f5ac0eda121e833d5f614bd agda/scripts/check.sh`

The third runs all eight parts, and CI runs the same parts on every head of the pull request.
