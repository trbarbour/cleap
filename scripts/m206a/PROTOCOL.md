# Step M206A: the public command before and now, fixed before the counted run

Tim chose on 1 January 2027 that `#logic_neg_confirm` refuses wrong evidence sooner, by the check of step M206's `#m206_mixed`. Base: main 89e97f47. **Before** is `#m203_one`, the command as it was from step M203A to this one. **Older** is `#m203_before`, the command until step M203A. All run in one process.

**Seen before.** Step M206 measured the same check on the same requests. So this only says whether the finished command keeps what the study found.

## 1. Where checks stop

Step M139A's 37 requests, by its unchanged `Runs.lean`, for the two commands in turns (before, now, now, before), three counted runs a turn. `scripts/m166a/answers.py` compares: every answer keeps its words, theorem and axioms, except that "undecided" may become a right answer. It names each request that is 100 ms slower.

## 2. Time, under Lean's ordinary limits

Step M206's program and requests, from syntax to message, after one round that isn't counted. The run ends at any difference in message, statement or axioms.

- *long* (13) and *new* (8): right evidence, and the first, the middle and the last line wrong. Three rounds each.
- *dense* (62) and *short* (623): right evidence, two rounds.
- *large* (6): once.

Conditions:

1. The same answers everywhere.
2. **A wrong first line**: together at most 0.90 of before, and no median over 100 ms slower than older.
3. A wrong middle or last line, and right evidence: together at most 1.05 of before in each set.
4. No median over 100 ms slower than before. A request that breaks this is run again for eight rounds, and both results are reported.

Budget: an hour.

## Repeated after the counted run

`repeated.tsv`: the requests of the four medians that broke condition 4, for eight rounds, by `M206_WAYS=now,again,mixed` and `wrong:repeated:8 whole:repeated:8` of `scripts/m206/run.sh`, where `repeated.in` has the three requests. And the requests of 160 and 220 days, which took longer in their one run: `whole:days:8`. That run was stopped before 300 days.
