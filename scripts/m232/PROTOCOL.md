# Step M232: what both searches still share after the first division, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1702.md`, M232 (PR 1763). Base: main ab819a02.

**The gap.** After a missed division `#logic_neg_find (changing := x)` makes a small second search. Step M221 lets it begin where the first search tried its first division, and saves 1.4% at most. Is there anything costly after that which both searches still do alike, and is it cheaper to notice than to do again?

**Known before this was written.**

- 40 recorded questions were looked at round by round, 21 of them also timed, while another build ran. Of the second search's time about 6% went into the work before the first divisions, 13% into the divisions of the first round, 81% into later rounds. No later round began with facts that a round of the first search began with.
- So the first costly step that both still do is the first round's divisions. The rule for them is proved (`M232Inside.findFrom_same`): the second search may begin after the last division whose state shows nothing that its limits would have changed.
- On those 21 the second search took 7.56 s, from step M221's marks 6.88 s, and from the new ones 6.87 s.
- No held-out question was asked.

## Questions

- **Recorded**: every question of step M210's record that reached the second search, as in step M221.
- **Held out**: 200 for each of step M210's seven families, drawn by a new seed (`m232` and the family's name).

## Expected

1. The same result for every question: answer, what stopped it, steps, divisions, rounds, facts, refused sums, and the evidence line by line.
2. No later round begins with the facts of a round of the first search. The first search has more than 40 facts by then, the second one 40 at most.
3. Where the order of the divisions is the same, the second search begins after about 30 divisions in the first half and 20 in the second.
4. That saves less than 1% of both searches, because only the divisions up to the fortieth fact are shared, and they are cheap.

## Rules

- **Stop** and tell Tim if a result differs.
- A solution is checked on its guards without Lean. A recorded question must have the answer that step M210 recorded.
- **Equality check against doing the work again**: for each later round the facts are compared with those of every round of the first search, and the time of that is set against the time of the round's work before its divisions.
- **Time**: one process alone, 48 questions spread evenly over both cohorts, four rounds, every other one backwards, medians. `plain` is the same first search without marks, so `marked` less `plain` is what the marks cost. The command's own first search is faster because it checks less (step M113).
- **A recommendation for the command** only if both searches together take at least 5% less time in both cohorts, and no question over 100 ms more. Otherwise the line of work on shared steps ends here.

## Changed after the count

- The count ran with two processes beside another build, not four alone. `JOBS` says so now. Only the shares of time depend on it.
- **Expectation 2 was wrong**: 11 later rounds of two recorded questions begin with the facts of a round of the first search. `later₂` in `Ask.lean` was added to look at these two: whether the archives are the same too, and whether the rule `arrive_again` holds. No question, answer or count changed.
