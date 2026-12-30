# Step M194: which limit stopped which search, fixed before the run

Base: 9af8c3685. Since step M182A `#logic_neg_find` makes a second search after some misses. Its message still speaks of one search.

## The audit, from the program text

1. If both searches stop, the message has the limits of the first one only. It doesn't say that there was a second one.
2. If there was no second search, it doesn't say so, nor why: after the limit for steps, after a table with too long numbers, or because no division was left out.
3. For a query without a choice it says "the fast search reached one of its own limits" and names none, unless the table stops too.
4. No limit is given with its value, and the two searches have different ones: 2,000 steps, 1,000 divisions and 60 facts, against 500, 300 and 40.
5. "A divisor wasn't tried" is said both where the divisions were used up, and where they were left out because there was no room for what they give.

## What is tried

`today` is the command. `both` is the private copy `M194Stops.respond`: the same searches and checks, and other words where a search stopped. Proved: the answer and the first search's limits are the command's (`look_same`), and "no second search" is said exactly where the command makes none (`whyNot_missed`).

## Against traces

`traces` runs both searches once more with counters of its own: the steps and the divided facts that the search notes, the longest number of a table, and the size of the last state. `measure.py` has the limits written down by itself, from the reports of steps M155, M161 and M182. Each limit that is named has to be reached by the counters.
For steps and tables the other direction is asked too: reached means named. Whether there was a second search has to follow from the counters alone.

Searches: step M182's 13,399, and step M186's 20 slow ones.

Wrong messages are made from right ones, with a limit left out or one more named, and the program has to notice them.

## Messages

1. Step M186's 95 queries with alternatives, at 200,000, 50,000 and 10,000.
2. Step M182's 615 queries whose first search missed a division, and that step's 60 others.
3. Steps M170's and M174's 877 requests.

`today` and `both` have to be the same text, letter by letter, except for the words after a stopped search. At the two smaller limits a request may end somewhere else, if it is at the edge of the heartbeats. Those are listed.

One example for each distinction is in `Cleap/Tests/M194Tests.lean`, with its whole message.

## Rules

- **Stop and tell Tim first** if a reply changes in anything but those words, or if a message is against the counters.
- No command changes in this step.

## Changed after the first run over the searches

- **The counter for long numbers was wrong, not the message.** The search notes a step only once it is allowed, so the counter never saw the number that was refused, and `measure.py` called 112 right messages wrong. Now each search also runs with 65,536 bits for a table, and the longest number there is compared.
- **The words were changed.** They named a limit twice, if both halves of a search had reached it, and had no fixed order. "Divisions left out, since there was no room for what they give" is said as the limit for facts, which it was in all 1,268 halves with it. The counters check this in each run.
- **One search made exactly its 500 steps and then ended for another reason** (`new plain|purse:73`). Its message doesn't name the steps, which is right, since none was refused. `measure.py` lists such a search apart.

## Changed before the first run over the messages

- At 200,000 the queries with four or eight alternatives of which one stays open are left out. There the table takes minutes, and the words are those of two alternatives, which are asked.
