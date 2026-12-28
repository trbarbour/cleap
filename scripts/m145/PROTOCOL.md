# Step M145: equal limits for every sum in `#logic_neg_find`, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1147.md`, M145. Tree: main 087b1f36.

**The question.** Today a sum of the rounds may have 128 bits, the last sum of a derivation 256, and a number of a table 1,024. Is the command better if every sum may have 1,024 bits, with its search, its check and its table in one run and under Lean's own limit?

**The two sides.** `now` is the library's `#logic_neg_find`. `equal` is `#m145_find` of `Equal.lean`, the same functions with `rounds := 1024, final := 1024`. Both are asked in one process, one directly after the other.

**Known before this was written.** From step M135: of its 1,610 requests the finder alone answers 986 now and 1,086 with the longer sums, and none is lost. Of the 77 sample requests the first way answers 34 and 44. From this step: the theorem `run_keeps`, and small requests with
room for only five or eight facts whose answer is lost. The program of the finder alone was tried on 1,500 new requests of seed 1450. It lost none, and 922 of the 925 answers are kept by the theorem. **So seed 1450 isn't used.** The commands had not been run.

## The requests

- **sample**: the 77 of step M135's second part, written by its own `queries.py`.
- **held misses**, **held answers**: from seed 1451, 300 each of `purse`, `crowd`, `circle`, `thick`, `digits`. The finder runs alone first. The eight misses of `now` with the most heartbeats of each of `purse`, `thick` and `digits` are taken, and the eight dearest answers of `now` that the theorem doesn't keep. The choice sees
  only the side `now`.
- **weeks**, **places**, **hard**: step LU4's requests, by its own `measure.py`: 78 weeks, the places with a closed request in `scripts/m33/Client.lean`, and the hard ones with large inputs and requested values.

## The runs

1. **The finder alone**, compiled, both sides: step M135's 1,610 requests again (`old`), and the 1,500 new ones (`fresh`). The program stops if an answer is lost against the theorem, or if the sides contradict each other.
2. **The commands**, one process after another on an idle machine: every request in five rounds at Lean's usual limit of 200,000. Which side is first changes from request to request and from round to round. In the first round also: the sample and the held requests at 20,000 and 10,000, and for each request `m145_fast`, the first
   way of each side with its share of the heartbeats, and `m145_parts`, its parts without a limit: the reading, the search, the statement, and the kernel's check inside its own thread, three times.
3. **Memory**: each sample and held request in a process of its own for each side. The number is the peak of the resident memory during the command less the memory at its start.

## The rules

- **Nothing settled is lost**: at 200,000, `equal` says yes or no wherever `now` does, in every round, and they never contradict each other. The sample's replies of `now` are also compared with step M135's record.
- **No unreported error**: each reply is an answer, the table's reply with a reason, or Lean's message about one of its limits. Requests of `places` that aren't closed must have the same error on both sides.
- **Every request whose median is more than 100 ms higher** with `equal` is named, with the median of the five differences. So is every one that is as much faster in the sample and the held requests, in total.
- **The kernel's check is cheap enough** (step M135's thresholds): the slowest with `equal` takes less than a second, and less than twice as long as the slowest with `now`.
- At 20,000 and 10,000 each settled answer that one side has and the other hasn't is named, `thick:9` in any case.
- By name, for the sample: answered directly, recovered by the table, open, or stopped by Lean's limit, on both sides.
- The overshoot is what the first way used beyond its quarter, and the command beyond its limit, in heartbeats. It is reported and has no threshold.
- A request that stops at Lean's limit in some rounds only is named.

**Expected.** Nothing is lost. The first way answers 44 of the sample. `digits:14` and `digits:22` become answers, so 59 of 77 are settled. Some requests of `purse` and `thick` are slower, since facts that were refused are now carried. At 10,000 a `thick` request may be lost.
