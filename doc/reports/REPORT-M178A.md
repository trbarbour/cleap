# Report M178A: queries with a choice between sums in `#logic_neg_find`

This puts step M178's result into the public command, by Tim's choice. Rules fixed before the run: `scripts/m178a/PROTOCOL.md`. Records: `scripts/m178a/data`, read by `measure.py tables`; its output is
`scripts/m178a/summary.txt`. The command before is the one of step M170A.

## Result

Asked for any result of a query with a choice between sums, `#logic_neg_find` now makes one search for each alternative. It names the alternative that has a result, or gives a contradiction for each when there is none.

Of 74 requests about such queries it answers 66 instead of 47, in 14.8 s instead of 71.7 s. **No answer is lost, and none is wrong.** Two requests that stay open take longer: 326 ms and 112 ms.

## 1. What changed

- **The command** reads a request as a plain query or as a list of up to eight alternatives (`NegFind.Task`). `M178Find.search` gives each alternative the command's own search and limits, and an equal part of the time.
- **"No result" needs evidence against every alternative.** `M178Ways.derives_iff` proves that the query derives a value exactly where an alternative does. The kernel checks the evidence on the query as it was written.
- **Where an alternative stays open and none has a result**, the message says what became of each, and then the table is asked. A stopped search is never a no.
- The alternatives are searched with step M174's division, which the study didn't have yet.
- The private command `#m178_find` is gone. `scripts/m178` needs the base of its own step, as other studies do.
- The two desk tutorials and Getting started print the new replies. `scripts/lu8/session.py run` compares all 78.

## 2. Replies

**Steps M170's and M174's 877 requests**: 852 have the text that step M170A recorded. The other 25 are queries with a choice. Five of them were open and are answered now: `sidesBare`, which is in both records, and `chosen` at three inputs.
The other 20 have the same answer, found by the search in place of the table.

**Step M143A's 941 recorded requests**, before and now: 931 have the same reply. Eight have the same answer from the search, and two, which are one request recorded twice, were open and are answered.

No reply of a query without a choice changed. 42 replies about step M178's queries were read from their text alone and are right.

## 3. Times

Medians of three repeats, one Lean process, nothing else running.

| requests | | answered before | now | seconds before | now | before, again |
| --- | --- | --- | --- | --- | --- | --- |
| step M178's | 44 | 27 | 42 | 56.9 | 6.3 | 56.8 |
| searches that stop, from the tests | 4 | 2 | 2 | 7.4 | 6.0 | 7.3 |
| step M174's queries of this form | 26 | 18 | 22 | 7.4 | 2.6 | 7.6 |

**More than 100 ms slower**: `halts(6)`, 3,264 to 3,591 ms, and `stops(6)`, 1,711 to 1,822 ms. Both were built so that searches stop at their limits. The table is asked after them, as before, and has no answer either.

The study named four other requests, `wall` and `walls`, that took 0.11 to 0.52 s longer. With the division they are answered, in about 0.1 s instead of 6 to 13 s.

## 4. What still goes to the table

- A request for one value of a query with a choice.
- More than eight alternatives (`nine`), a choice between results that aren't sums, and an alternative that the command wouldn't read as a query of its own.
- `(changing := x)` isn't read for a query with a choice, and the line says so.
