# Step M179: queries with choices, asked for one value, fixed before the run

Question: can `#logic_neg_find` answer whether one value is a result of a query with a choice between sums, by one search for each alternative (step M178A) with the value's two rows (step M170)? What does it cost?

Base: main 792233c3 (#1437). `before` is `#logic_neg_find` there, and `now` is the private `#m179_find`. The limits, the search and the kernel's check are the same.

Seen while the files were written: the requests of `Cleap/Tests/M179Tests.lean`. No request below had been asked for a value with either command, except that step M178's tests have `both.input 7`, which isn't among them.
`HeldChoice.lean` had been compiled. The truth of each request had been worked out in `measure.py`, by hand and by trying small numbers.

## Requests

182 about queries with choices.

- **Back**, 112: for each of step M178A's 74 requests the number that `#logic_neg_find` displays, and the number after it. Where none is displayed, the first input's number. The two about `cs` are left out: no number is
  displayed, and it has no choice between sums.
- **Held out**, 70, of seven new queries: `fares` (one number from two alternatives with different witnesses), `parcels` (a choice with a name), `shift` (each alternative binds a `d`), `six`, `gate` (a fixed result), `jam` (an
  alternative whose search may stop) and `ninth` (nine alternatives).

All that the command answers already:

- Steps M170's and M174's 877 requests, 542 of them for a value. The text has to be the one that step M178A recorded.
- Step M143A's 941 recorded requests, before and now.

## Rules

- **Stop** and tell Tim first if a reply contradicts the truth, if an answer is lost, or if a text is wrong.
- **Text**: `measure.py` reads each reply of the search as a person would. "Has a result, by alternative i": the numbers under the displayed names satisfy that alternative's guards and give the value. "Excluded": there is evidence for each
  alternative, each displayed line follows from that alternative's guard with that number or from the value, and together they fail, on all numbers up to 8. An open reply has at least one open alternative.
- **Direct gains** are requests that the table answered and the search answers now. **Settled gains** were open and are answered now. They are counted apart.
- **Each displayed number asked back** has to be accepted, where the query is one that step M178A searches.
- **Time**: one Lean process and nothing else running, three repeats, which way is first changes. Medians, and heartbeats. `before` runs twice, to show the noise. Each request more than 100 ms slower is named.
- `#m179_find` reads a request for a value of such a query twice, first as the command does. This is counted against it.
- **Worth a proposal** if nothing is lost, every text is right, and the sum of the times isn't larger.
- Budget: an hour.
