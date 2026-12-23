# Report: step I13 (the last look before a merge, and why a change overtakes)

22 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I13.md` · Trace `doc/trace/I13.md`

## 1. Summary

- **I13.1:** a merge now needs a look at everything in which no read had to wait for GitHub, with the head and `main` read once more at its end. The function that merges accepts nothing else. A merge request without an answer is never repeated blindly.
- **I13.2:** when a change is chosen before an older one, the older one's record says what that is expected to cost it. Without a reason it may not use up the older one's 45 minutes.
- **I13.3:** the race is timed by one clock, from its start to its verdict, and stands beside ordinary builds of the same tree.
- **I13.4:** the log shows every landing, conflicts included, and the time from opening.

**A finding:** the one overtake of the last round wasn't worth it. 324 went before 323 "so the others are rebuilt once"; by the estimate, all three orders rebuild the same number of modules, and 323 would have landed about twenty minutes earlier (`doc/integration/merge-log.md` section 3.11).

No gate is weaker than before, and no verdict is reused that wasn't.

## 2. The last look (Q1 to Q4; T1 to T3, T5)

| Test | Case | Result |
| --- | --- | --- |
| T1 | `main` or the head moves during the last look, in a read that pauses, and in one that doesn't | no merge request; the look is made again |
| T2 | reads pause, twice, and nothing moved | two looks thrown away, then one request |
| T3 | no answer: merged as recorded | landed, one request |
| T3 | no answer: not merged | the look again, then a second request |
| T3 | no answer: not merged when read, merged after that | landed, one request |
| T3 | no answer: merged with other parents | stops as an incident |
| T3 | no answer three times; a refusal by GitHub | stops; stops at once |
| T5 | a mutant without the second reading | sends the request that T1 forbids |

The tests run the queue's own loop, with GitHub's answers replaced.

**Choices.**
- T1 as the brief words it, with a read that *pauses*, wouldn't catch the mutant of T5: the pause alone throws the look away. So T1 has a second form in which `main` moves during a read that doesn't pause.
- Q2 is done by a type, `FreshLook`, whose construction checks the conditions. A type checker rejects anything else as the argument, and a stale look can't be made into one at run time either.
- A look counts as paused when any read of GitHub in the process was tried again. A slow read that succeeds at once isn't a pause; the second reading covers it.
- An answer of GitHub that refuses the merge (HTTP 4xx) stops the queue, as before.
- The parked landing of two changes together (step I8) keeps its older recheck. It can't be started.

**How often, and how long** (what the brief asks to report): in the thirteen landings after this step's own (22 December, 21:19, to 23 December, 01:05) no look was thrown away and no request went without an answer. Each would be an event of the change's record, with its time.

## 3. The cost of an overtake (Q5 to Q7, T4)

The estimate takes the import graph of the merged trees. A refresh must build again the modules that both the change and what landed since its last test reach; the others are in a store. The minutes are a straight line through the fifteen landings of 22 December, with a deviation of 3 minutes.

- If no estimate can be made, for example because the two changes conflict, a reason is needed: an unknown cost isn't a small one.
- A change that waits for the other one is registered as blocked, so it isn't overtaken and none of this applies.
- **A disagreement, small.** The brief has the record hold the oldest change's cost only. The review also asked for the cost to the others behind it (322). The replay has it; the record doesn't.

## 4. The race by one clock (Q8)

`whole_s` runs from the start of the ordinary build to the verdict, with the deleting of outputs and the change of store inside. No landing has it yet. What an ordinary build would have taken is now observed and not only estimated: the early build itself is an ordinary build of the same tree, and `main`'s own run is another, where it compiled about as many modules.

| Change | Its build (two parts, without the change of store), s | Ordinary builds of the same tree, s | Estimate of step I12, min |
| --- | ---: | --- | ---: |
| 323 | 524 | 778 and 643 | +0.5 |
| 322 | 193 | 483 and 640 | +2.8 |

So the estimate was cautious in both cases. The ordinary builds ran on other machines, and two of the same tree differ by up to a third, so two pairs decide nothing. The count toward the ten pairs is unchanged: four, two of them made by hand.

## 5. Every landing (Q9)

`doc/integration/merge-log.md` section 3.11. With 325, which section 3.10 left out, eight of ten landings were within 45 minutes and the longest took 81.

## 6. The verdict on early builds (step I12, L9)

`doc/integration/merge-log.md` section 3.12. The queue has now made nine early builds of trees that it predicted exactly. All nine were used: +22.7 minutes by the cautious estimate, for 86 runner minutes. A red, an unused and a late one were made by hand on disposable drafts (344 to 347, closed): none was used, and none cost the change more than 0.1 minutes. So early builds pay, a little, and stay.

## 7. Proposals

None for the design. Tim may delete the branches `shadow/...`, `claude/i12-pair-trial` and `claude/i13-trial-...`; this access can't.
