# Step M203A: the public command before and now, fixed before the counted run

Tim chose on 31 December 2026 that `#logic_neg_confirm` gets the check of step M203's `#m203_one`. Base: main d9903a84. `#m203_before` is the command as it was, in the same process.

**Seen before.** Step M203 measured the same check on *long*, *new* and *short*, so those only say whether the finished command keeps what the study found. *Dense* is new for this check, but for one request. In a trial, a line that adds up 1,100 to 1,900 rows was accepted before and stopped the new check at the recursion depth. The command has a second try for that, with the check before. `M203ATests` tests it.

## 1. Where checks stop

Step M139A's 37 requests, by its unchanged `Runs.lean`, for the two commands in turns (before, now, now, before), three counted runs a turn. `scripts/m166a/answers.py` compares: every answer keeps its words, theorem and axioms, except that "undecided" may become a right answer. It names each request that is 100 ms slower. A stop at the recursion depth now takes both checks.

## 2. Time, under Lean's ordinary limits

The commands take turns in one process, with `#m203_before` a second time as a control, after one round that isn't counted. Times are from syntax to message; step M203 measured the text to syntax apart. The run ends at any difference in message, statement or axioms.

- *long*: step M203's 13. *new*: its 8. Four rounds.
- *dense*: the 62 dense and progressively filling requests of step M159. Three rounds. Then the check alone, with its heartbeats, one round.
- *short*: step M203's 623. Three rounds.
- *wrong*: long and new, with the first line wrong and with the last one wrong. Two rounds.
- *large*: step M203's six, once.

Conditions:

1. The same answers everywhere, and nothing that was accepted stops.
2. Together at most 0.45 of the time before for long, 0.50 for new, 0.65 for dense, and 0.85 for short.
3. With right evidence, no median is over 100 ms slower.
4. With a wrong last line, together at most 0.85. **A wrong first line may be noticed later**, as Tim was told. Each median over 100 ms slower is named, and none is over 700 ms.
5. No dense request needs more heartbeats. One that does is named.

Budget: an hour and a half.

## After the counted run: the stops again

All 37 requests of part 1 kept their answers, but 23 were 0.5 to 1.3 s slower (`answers-first.txt`). In that version the check before ran after every stop at the recursion depth. In most of these requests a large public number is the reason, and both checks stop at it. Now it runs only if a line adds up more than 500 rows (`M203Fast.longSum`). Part 1 is run again with that version, by the same rules. The times of part 2 are from the first version, since nothing there stops at that depth.

**Result.** The 23 are no longer slower. `computed-right-5001` was 114 ms slower, with 0.54 s and 0.83 s in its two runs. So the two requests that begin with `computed` were timed again, twelve runs each in the order before, now, now, before: `answers-repeated.txt` (command, request, three times in microseconds).
