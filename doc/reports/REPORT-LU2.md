# Report: step LU2 (the fast finder inside `#logic_neg_show`)

27 December 2026 · source: `doc/reports/REPORT-LU1.md`, section 5, proposal 1 · base: main aa817e4e with step LU1, Lean 4.36.0 · code and data: `scripts/lu2/` (`PROTOCOL.md` was fixed before the runs) · trace: `doc/trace/LU2.md`

**With step M30's finder in front, the command answers every week of the client, in at most 0.4 seconds, also where today's command stops at Lean's limit after 16. On the 299 requests of the checked-in files no answer is lost, 32 more are answered, and the total time falls from 166 to 42 seconds. I propose to offer it as a command of its own and to leave `#logic_neg_show` as it is.**

The live command isn't changed. A file that imports `scripts/lu2/Command.lean` gets a second elaborator for it. A cap on the finder's numbers is included (step M113, 1,024 bits). What it finds is checked by the kernel on the query itself.

## 1. The weekly client

26 weeks, each at three sizes. Times are of the whole command.

| Hours needed a day | Today | Finder first | Today with a quarter of its limit, then the finder |
| --- | --- | --- | --- |
| 2 | 26 answered, median 1.6 s, most 5.0 s | 26, median 0.31 s, most 0.32 s | 26, median 1.7 s, most 4.9 s |
| 8 | **14** answered, median 5.3 s, most 16.2 s | 26, median 0.31 s, most 0.32 s | 26, median 4.0 s, most 5.3 s |
| 120 | **18** answered, median 7.1 s, most 16.3 s | 26, median 0.38 s, most 0.40 s | 26, median 4.8 s, most 7.1 s |

All answers agree with the enumeration of step LU1. Refusing a plan that isn't allowed takes 0.24 s in place of 7.0 s. The question for a plan *besides* a given one has choices in it, so the finder isn't asked, and it takes 2.1 s as before.

**The explanation is the one that step LU1 missed.** Without Ben's Thursday, today's command shows 12 of 46 nodes of a case split that begins on Monday. The finder's reply is complete:

```
certified: no result at this input, since these can't hold together (…):
  guard 10: aThu ≤ 0
  guard 11: bThu ≤ 1
  guard 12: 2 ≤ aThu + bThu
```

## 2. The requests of the checked-in files

299 requests, three times. Medians per request:

| | yes | no | open | median | 95% | most | all together |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Today | 99 | 155 | 45 | 131 ms | 3.0 s | 17.0 s | 166 s |
| Finder first | 100 | 186 | 13 | 51 ms | 0.5 s | 5.4 s | 42 s |
| Today with a quarter, then the finder | 100 | 186 | 13 | 140 ms | 3.1 s | 5.6 s | 152 s |

- **Gains of the finder first:** 32 answers, and 82 requests are faster by more than 100 ms. **None is slower by more than 100 ms.**
- The finder answers 200 requests, and it had an answer each time it was asked. The other 99 aren't eligible: they have choices, ask for all rules, or bring an answer along. They cost 11 ms more (median), for the test.
- The search itself takes 1 ms. Reading the request and the kernel's check take the rest.
- The cautious order isn't worth its price: it keeps today's messages, but it also keeps most of today's waiting. Three requests are more than 100 ms slower with it (`pinnedOff` 181, `part` 112, `round3H` 111).

## 3. What would be lost

1. **The reply would no longer show the answer object.** `#logic_neg_show` displays what the query's table answers, and the kernel confirms that display. The finder knows nothing of the table. In all 32 gains the table's answer is "open", in some because the table leaves a rule out on purpose, and the command would say "no" (31) or "yes" (1). That is true of the query and not of the answer that a program gets from `replyAny`.
2. **Other examples.** Of 66 requests where both say yes, 3 show another result (for instance 60 with `a = 20` in place of 80 with `a = 40`) and 37 show other private numbers, or numbers where there were none.
3. **The rule and its tree** are gone from 102 replies that say "no", and with them the lines on the round's cuts. Many `#guard_msgs` in the repository quote these texts.

## 4. What I propose, for Tim to decide

**A command of its own, such as `#logic_neg_find`, with the finder first and nothing changed in `#logic_neg_show`.** It asks about the query, so point 1 doesn't arise, and no checked-in message changes. Where the finder isn't eligible or stops, it shows today's reply and says so. The guides would name it for the first question of a new user. Its price is a second command to explain and to keep.

The fixed rule of `PROTOCOL.md` compared only the orders inside today's command, and there it chose the finder first. I didn't foresee point 1 when I wrote it.

If it is wanted inside `#logic_neg_show` all the same, the finder should go first, and the messages of the repository have to be renewed in the same change.

## 5. What this doesn't show

- The requests are my client and the repository's own examples. None is from a user.
- Step M124's second search isn't in. It concerns guards with a common divisor, and these requests never needed it.
- The names of the guards in a "no" are enough for the contradiction. They needn't be the fewest.
- The finder's words and the guards that it writes out are made from the checked evidence and from rows read by reduction. As in today's command, the step from data to words isn't checked by the kernel.
- A query that wasn't generated brings no names for its unknowns. The first version left their terms out of the guards that it writes. Codex found this in review. Now they are numbered, as in today's command. All replies of `first` to section 2's requests are word for word the same with the correction, and the times are from before it.
- `capped` recognises an answer by the first words of today's text. A real change would use the status itself.

## 6. Checks

Spoiled evidence is refused (`lu2_controls`): in five requests, of both kinds and both answers, the finder's evidence was accepted and all 12 false ones were refused. `summary.py` stops at an answer that is wrong or differs from today's, and at a reply that changes between repeats. `mypy --strict` on the scripts.

**Machine:** a cloud container with 4 processors, two Lean processes at a time. The weeks were run once for each size, the other requests three times, with the order of the three commands changing from request to request.

**Run again:** `lake build`, then in `scripts/lu2` `lake build`, `measure.py weeks 1|4|60 DIR`, `measure.py plans DIR`, `measure.py queries 0|1|2 DIR` and `summary.py DIR`: about 20 minutes.
