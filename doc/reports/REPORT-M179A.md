# Report M179A: one value of a query with choices in `#logic_neg_find`

This puts step M179's result into the public command. Tim chose "Teach the command" on the card "Teach `#logic_neg_find` to check one value of a choice query?" on 29 December 2026; the change was built and measured before that answer. Rules fixed before the run: `scripts/m179a/PROTOCOL.md`. Records: `scripts/m179a/data`, read by `measure.py tables`; its output is `scripts/m179a/summary.txt`. The command before is that of main 029a36c0.

## Result

Asked for one value of a query with a choice between sums, `#logic_neg_find` now searches each alternative for it. It names the alternative that has the value, or gives a contradiction for each: "this value is excluded, since no alternative has it".

Of step M179's 182 requests it answers 174 instead of 117, in 29 s instead of 148 s. **No answer is lost, and every text is the one that the study had checked.** One request is over 100 ms slower: `jam(4)` for 8, 2,574 to 3,014 ms.

## 1. What changed

- **One search for both kinds of request.** The study had a second copy of step M178A's search. Now `M178Find.search` takes a `Question`: what the kernel is asked, and the words. `anyResult` is the one that the command had, and `oneValue` in `M179Find` is new. The alternatives, limits and shares of time are the same.
- **The answer** `NegFind.Choice` has a third case, `excluded`, with the requested number.
- **The request is read once.** The study's command asked the old command first, so it read the request twice.
- **`(changing := x)`** with a value says what it says for a query without a choice: "only said for a request for any result".
- The private `#m179_find` is gone. `scripts/m179` needs the base of its own step, as other studies do. `M179Ways` is as it was, but for a comment.

## 2. Replies

| requests | | the same text as in step M179's record |
| --- | --- | --- |
| step M179's | 182, before and now | all |
| steps M170's and M174's | 877 | all |
| step M143A's, before and now | 941 | all, but for the command's name in the errors |

That study had read each reply of the search from its text alone. So the 49 of the 941 that changed are the ones that it lists: none is lost. Four other test files print a new reply, for a request of this kind.

## 3. Times

Medians of three repeats, one Lean process, nothing else running.

| requests | | answered before | now | seconds before | now | before, again |
| --- | --- | --- | --- | --- | --- | --- |
| step M178's queries | 71 | 44 | 69 | 85.3 | 9.5 | 83.4 |
| the tests' | 6 | 6 | 6 | 10.4 | 0.6 | 10.4 |
| other and existing queries | 35 | 26 | 32 | 11.7 | 2.9 | 11.9 |
| held out in step M179 | 70 | 41 | 67 | 40.5 | 16.1 | 41.5 |
| all | 182 | 117 | 174 | 148.0 | 29.2 | 147.2 |

**More than 100 ms slower**: `jam(4)` for 8, by 440 ms. The query was built so that one alternative's search stops at its limits. After it the table is asked, as before, and has no answer either. The second run of the old command took 2,981 ms, so part of the 440 is scatter. The study had 314 ms, and the heartbeats rise by 8%.

## 4. The guides

- **The exercise with a choice** (`scripts/lu9`): "Ask the number back" had a yes from the table for 4 and an open reply for 5. Both are settled now. Question 3 asks for what is different when the number is a rule.
- **The second desk session** (`scripts/lu7`): "A reply that proves nothing" needs an open reply. It asks `#logic_neg_show`, which still has one, and then lets `#logic_neg_find` settle both numbers.
- **Getting started** no longer calls such a request the usual case for the table.

`scripts/lu8/session.py run` compares all 100 replies of the guides: 45 of 45 steps are as printed.

## 5. What still goes to the table

More than eight alternatives, a choice between results that aren't sums, a `match` in an alternative, and unknowns that are bound inside the value of a name.

Step M181's private `#m181_find` landed while this change was in review, and it copied the search. It now takes the same `Question`, so it has the look before each alternative for one value too. Its recorded measurements are from before.
