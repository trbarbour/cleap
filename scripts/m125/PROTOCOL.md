# Step M125: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-976.md`, M125. Tree: 2b7e0f87 with `Cleap/Bridge/M125Lazy.lean`. When this was written nothing had run on the streams below.

**The question:** a system of guards changes, and step M53 finds after some edits that there is no solution. Is it worth naming the rows behind it only when an edit or a reader asks, or at once,
or is a new run each time the best?

## The streams

| Set | Requests |
| --- | --- |
| `fresh`, `unit`, `sparse`, `difference` | step M35's, the first 1,000 of each |
| `mixed` | step M109's, with coefficients from -3 to 3, the first 1,000 |
| `later` | drawn for this step (seed 125) and held out: 4 to 6 unknowns, 6 to 11 rows, coefficients from -4 to 4, 1,000 |

Requests with a row that can't hold by itself are left out, and no edit makes one. Each request gives two streams.

| Kind | The edits |
| --- | --- |
| `edit` | 16: twice one of each class below, in an order from a fixed seed |
| `grow` | 8: `add` and `stronger` in turn. No names are ever needed |

| Class | The edit |
| --- | --- |
| `add` | a row of the next request with as many unknowns |
| `drop` | one row goes |
| `back` | the row that was dropped last comes back at the end, or a copy of the first row if there is none |
| `coefficient` | one coefficient of a row is 1 larger or smaller |
| `weaker`, `stronger` | the constant of a row is 1 or 2 smaller, or larger |
| `factor` | one row times 2 or 3 |
| `same` | a row is put in its own place, as an editor does that sends too much |

An edit is called **unused** if it changes or drops a row that isn't named. The order takes out all unknowns but the first, from left to right, with at most 200 rows.

## The ways, and what is asked

| Way | After an edit |
| --- | --- |
| `again` | a new run of step M53 |
| `eager` | the names are worked out after each run that ends in a contradiction. An edit is compared with them |
| `lazy` | the outcome is kept, and the names are worked out when an edit takes something from a row of that run |

Each is asked for the reply after every edit, and for an explanation (the places of the named rows) **never**, **after every fourth edit**, or **after every edit**.

## The measures

1. **Agreement.** `lazy` and `eager` must have the same reply and the same names at every moment, and must know every contradiction that `again` finds. `lazy.py` tries small numbers on the named
   rows of each moment. Any failure ends the run.
2. **Work:** runs of step M53 and extractions, by class, and unused edits apart.
3. **Time** of the compiled code for a stream, median of five with the ways in turn, on a machine that does nothing else. Small objects once.
4. **Memory** that is retained for each contradiction: the growth of the process with 20 states for each request at its start, less the growth with only the replies. And the numbers in the
   rows that are kept.

**The rules**, for the `edit` streams of each set:

- **`lazy` instead of `eager`** if it takes at most 95% of the time in each set where no explanation is asked, and at most 102% where one is asked after every edit.
- **`lazy` instead of `again`** if it takes at most 90% of the time in each set, for each of the three ways to ask.
- **The memory is acceptable** if it is at most 10 KB for a contradiction in each set, on average.
