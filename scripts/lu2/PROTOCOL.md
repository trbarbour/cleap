# Step LU2: what is compared, fixed before anything was timed

Question: if `#logic_neg_show` had step M30's finder, what would a user of the weekly client gain, and what would users of the earlier queries lose? Step LU1 found that the
command's own search stops the whole command on some weeks, so a finder that runs only after it never runs there. Step M39 modelled the two places. Here the command itself runs.

## What is changed

`Command.lean` gives `#logic_neg_show` a second elaborator, which exists only in files that import it. The live command isn't edited. Option `lu2.order`:

| Order | What runs |
| --- | --- |
| `today` | the live command, through the same entry |
| `first` | the finder where the request is eligible; if it has no answer, `today` |
| `capped` | where the request is eligible: `today` with a quarter of the command's heartbeats. Without an answer from it, the finder. Without one from that, `today` with all heartbeats. Other requests: `today` |

- **Eligible** is step M39's test (`M39When.eligible`), read by reduction.
- **The finder** is step M113's: step M92's answers with 1,024 bits for each table, and the other limits as they are there. Step M124's second search concerns guards with a common divisor.
  The weeks have none, so it isn't in.
- **What the kernel checks**: `M33First.Against.no` or `reaches_yes`, on the request's own term and input. An answer whose check fails isn't shown.
- **The message** gives the result with its private numbers, or the guards of the contradiction, each written out.

## Requests

1. The 26 weeks of step LU1 with its numbers, and with all numbers times 4 and times 60.
2. Every request to a generated table in the checked-in files (`scripts/m33/Client.lean`) that is a closed term. An answer that a file supplies stays supplied.
3. `given` and `other` of the client, as requests with many inputs and with choices.

## Measures

1. Answers: against `today`, and for the weeks against the enumeration of `scripts/lu1/weeks.py`.
2. What the user sees: how many answers change their value, their numbers or their explanation, and the length of the message.
3. Elapsed time of the command. For a request the orders run one after another in one process, and the first one changes from request to request. Three repeats of set 2, one of set 1.
   Two processes at a time. Lean's default limit of heartbeats holds in all runs.
4. Failure controls: spoiled evidence must be refused.

## Rules, fixed now

- **Gate**: no wrong answer, and no answer of `today` lost. An order that fails is not proposed.
- **Useful**: at 4 and 60 times the hours it answers at least 20 of the 26 weeks.
- **Cost**: by the 100 ms rule, every request on which the median is more than 100 ms above `today` is named.
- **Choice**: `capped` keeps today's messages, so it is proposed if it answers what `first` answers and no week takes more than 2 s longer than with `first`. Otherwise `first`.

The choice of the command's order stays Tim's. Changes after the first run are listed below, with their reason.

## Added after the runs

- Before this file was committed, `first` had answered two of the weeks (the base week and Ben without Tuesday or a Thursday hour) to see that the command works. Nothing else had run.
- Set 2 counts each place where a request stands in `Client.lean`: 333 places, 34 of them not closed terms there. Step M33 counts 216 different requests.
- **The rules chose `first`**: `capped` answers the same, and is up to 6.7 s slower on a week. The report proposes `first` under a name of its own, for a reason that I hadn't thought of here: 31 requests go
  from "open" to "no", although "open" is what the answer object with its table says.
