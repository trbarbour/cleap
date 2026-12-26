# Step REP43 (December 2026): clients that choose their next question

Brief `doc/TASK-LEAN-AFTER-692.md`, REP43. Report `doc/reports/REPORT-REP43.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Plan` | brief: a restricted class of clients choosing their next demand from a previously read bit | type: a tree of questions; none is asked twice and at most `n` are |
| `Out`, `Plan.tm`, `Plan.follow` | brief: fix the observation type and cost before comparing | definitions: the answers, padded to `n` bits, and what a run shows of its choices |
| `plan_client` | D24: tests are real clients | theorem: the program of a plan agrees on two pieces exactly if they answer its questions alike |
| `four_questions` (tests) | brief: prevent packing a test suite into one result | theorem: no path has more than four questions; one run, one path |
| `says`, `demands_says` | which answers can't vary, without a bound on the runs | theorem: read from the text of the program |
| `Shape.like_of_ends`, `by_paths` | what a client that chooses sees | theorem: no more than its paths, each as a fixed order |
| `one_known`, `Known.put`, `Known.take`, `Known.without` | a known field may be put into a later order or taken out of it | theorems (the first three also in REP38, whose change was pending) |
| `enough`, `enough_client` | brief: replace two fixed orders while preserving agreement for all pieces and environments | theorem, for bits in any nesting |
| `groups`, `splits` (tests) | brief: use REP29's separation witnesses | kernel-checked: 29 groups against all 38 orders |
| `eighteen_iff`, `decides_iff` (tests) | the exact families of fixed orders | theorems |
| `misses`, `usual_paths`, `swap`, `least` (tests) | brief: prove an obstruction for that class | theorems, for every client of the class |
| `least_met` (tests) | the bound is met within the class | theorem |
| counts after `eighteen_iff` (tests) | brief: count distinct clients and worst demands separately | kernel-checked |
| `hidden` (tests) | brief: a constant selector that hides an untested branch | theorem |
| `two_in_one`, `tossed` (tests) | brief: no inference to an unrestricted lower bound | theorem: a client with a choice of its own is worth two |
| `four_decide` (tests) | input for REP45 | theorem: 57 orders for four fields |
| `scripts/rep43/orders.py` | a second reading of the claims that shares no code with Lean | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP43.txt` |
