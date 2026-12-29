# Step M178: choices between sums, fixed before the measurement

Question: can `#logic_neg_find` answer "any result" of a query with a choice between sums, by one search for each alternative? What does it cost?

Base: main 5a3df3da (#1375).

Seen while the files were written: the queries of `Cleap/Tests/M178Tests.lean` had been asked with both commands. No request of `Held.lean` had been asked. Its file had been compiled, and the truth of each request
had been worked out in `measure.py`, by hand and by trying all numbers up to 12.

## Requests

44 requests of the ten queries of `Held.lean`.

- One guard outside and guards inside: `ride`, `tariff`. `rideLoose` is `ride` with the outer guard in the first alternative only. Two inputs, (22, 3) and (12, 2), have a result in `rideLoose` and none in `ride`.
- Three alternatives, four through a name and a choice after it, and eight through three names: `pack3`, `pairUp`, `eight`.
- Searches that may stop: `wall`, `walls`. Step M163's `boxes` has the same trap. Whether these stop wasn't known.
- `plain` has no choice. `nine` has nine alternatives, one more than the command takes.

## Rules

- **Stop** and tell Tim first if a reply contradicts the truth, or if a text is wrong.
- **Text**: `measure.py` reads each reply as a person would. "Has a result, by alternative i": the numbers under the displayed names satisfy that alternative's guards and give the result. "No result": there is
  evidence for each alternative, each displayed guard follows from that alternative's guard with that number, and together they fail, on all numbers up to 8. An open reply has at least one open alternative.
- **Lost and gained**: a request that `#logic_neg_find` answers and `#m178_find` doesn't, and the other way round. Each lost one is named.
- `plain`: the same text as `#logic_neg_find`.
- **Time**: one Lean process and nothing else running. `#logic_neg_find`, the fast part of `#m178_find` and the whole of it take turns, the order is reversed every second time, five turns count, medians. The
  heartbeats are given too. Each request where the whole of `#m178_find` is more than 100 ms slower is named.
- **Worth a proposal** if nothing is lost, every text is right, and the sum of the times isn't larger.
- Budget: 15 minutes. A run that takes longer is reported as such.
