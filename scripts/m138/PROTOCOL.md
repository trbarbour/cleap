# Step M138: what is repeated and how, fixed before anything was run

Question: does step LU2's experiment give the same again, if someone else counts, times and checks it? Its record: 333 places, 299 of them closed requests, 200 answered by the finder, 32 answers
that the live command doesn't have, all 78 weeks answered, and no request slower by more than 100 ms.

Base: main 2d490bf5, which has `#logic_neg_find` (step LU4). The author of this study wrote neither LU2 nor LU4. Before this file was committed only `inventory.py` had run: it found 503 places in the
files as step M33 read them (b5119ef4), 498 of them with a request, 332 different ones, and these are the ones in step M33's list. No request had been put to Lean.

## What is new and what is shared

Shared: the files at b5119ef4, the 26 weeks of `scripts/lu1/weeks.py`, and the library with its commands. Written anew: the search for the places, the reader of outcomes, the order `capped`, the clock, and the tables. Nothing of `scripts/lu2` or
`scripts/lu4` is used.

| Order | What runs |
| --- | --- |
| `show` (LU2's `today`) | `#logic_neg_show` |
| `find` (LU2's `first`) | `#logic_neg_find` |
| `capped` | where the search is for the request: the table with a quarter of the heartbeats; without an answer the search with a quarter; without one the table with all. Other requests: the table |

LU2's `first` was a patch of the live command. `#logic_neg_find` is what came of it, so that is what a user has.

## The requests

1. **Places**: each place, with the reason if it has no request that Lean can ask. A reason is Lean's own message. The run of the reply is replaced by the default run, as in LU2.
2. **Different requests**: two places have the same request if query, inputs and requested value are the same data, and both or neither bring an answer or ask for every rule. Step M33's 216 leave the last two out.
3. **Weeks**: 26, with hours times 1, 4 and 60. Step LU2's three questions about a plan.
4. **Held out**, that is, asked by no earlier step: 76 requests to the five queries of `HeldOut.lean` (coefficients 2, 3, 4, 5, 6, 7, 10 and 15; two of the queries have choices); the 26 weeks times 7, 5 of them times 10^12, and 20 random
   weeks from the seed 138; and what the files ask today and didn't ask at b5119ef4 (154 places, among them many that finder steps wrote as hard cases).

## What is compared, and by what

- **Outcomes are data**: the constructor of the table's status, the type `Reply` of the command, never the first words of a message.
- **Evidence is replayed**: for each direct answer `summary.py` works out by itself whether the rows hold at the numbers, or whether the derivation leads to a row that no numbers satisfy.
- **Right answers**: for weeks a formula of my own (each person's least and most hours), compared with step LU1's enumeration at size 1; for the five held-out queries trying all numbers.
- **Wrong evidence and other scopes**: each direct answer is changed in up to nine ways, and put to the other requests of the same query. The weeks are put to one another, all 650 pairs. Python says beforehand
  what is valid: some changes and some neighbours are. The kernel's verdict must agree in **both** directions.
- **Unnamed unknowns**: the rows in the message are read back from the text and must be the rows of the evidence, with names and without.
- **Time**: one Lean process at a time and nothing else running. Each request runs in all orders one after another, and which one is first changes from request to request and from repeat to repeat, so over a set each order
  is about equally often in each position. The three sizes of the weeks change places too. Three repeats. For the weeks times 7 one, and times 10^12 only `find`. Medians of three. Different requests are timed once each and weighted by their places where LU2's sums are compared.
- **Same command twice**: `show` and `find` run a second time in the same turn for the places and the held-out requests, and `find` for the weeks. The difference is what chance does.

## Rules

- Gate: a wrong answer, an accepted piece of evidence that Python calls invalid, or a refused one that it calls valid stops the study and is reported first.
- Reproduced means the same number for counts, and for medians within a fifth. Each difference gets an explanation or is called unexplained.
- By the 100 ms rule each request is named whose median with `find` is more than 100 ms above `show`, with the two repeats of the same command beside it.
- No miss in these sets isn't a proof that there is none. The report says what kinds of requests were never asked.
- Budget: 2 hours of timing. If it doesn't suffice, the third repeat of the weeks goes first.

## Changes after this was fixed

- After the first reading of the later files' requests: `Again.lean` counted a large input of the form `Val.ofNat 10^30`. Now it takes the number as it is written, and a request that it still can't read is
  written down as such. The later files' requests were read again, and so were the held-out weeks, since the weeks times 10^12 weren't read at first. Nothing had been timed.
- The files hold 333 different texts if their `open … in` counts, 332 otherwise. The protocol above said 332.
- During the first repeat: it takes longer than I had expected, so the random weeks are timed once and not three times. Otherwise the budget would go at the cost of the 78 weeks.
