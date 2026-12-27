# Protocol of step M128A: `#logic_neg_confirm` before and after the message for a stopped check

Written before the counted runs. The command before is the one of main 30d74324, in a checkout of its own. Both checkouts run the same file, `Runs.lean`, on the public command and nothing else.

**Requests.** The 46 of step M116: `boxes` at eight public numbers from 1 to 7,001 with right evidence, a wrong first line, a wrong second line, a wrong end and a missing rule, and chains of 100, 250 and 400 lines, right and wrong at the last. In addition: right and wrong evidence at public
numbers that are themselves a computation (2,001 and 5,001), right and wrong evidence at 4,001 with a heartbeat limit of 100, and right evidence at 5,001 with a depth of 20,000 after it failed at the default.

**Claims.**

1. The same requests are accepted. Each accepted one adds the same constants, with the same types, proofs and axioms.
2. A refusal that names a reason keeps its words. Only an answer that was a bare limit error changes.
3. No right evidence is called refused, and none that is wrong is accepted.
4. Every request that ends without a reason says either that the evidence is refused or that nothing is decided.
5. No request takes 100 ms longer at the median. That would go to Tim before the change lands.

**Time.** The whole command, with the elaboration of the request and the installation of the theorem. The two checkouts take turns (before, after, after, before). In each turn a request runs once uncounted and then five times, and the environment is put back each time. So there are ten counted runs a
side. A difference of 5% or more at the median is reported as a gain or a loss.

## After the first runs

- The first run had the module's name in the names of the constants, so claim 1 failed for the instrument's sake. `run.sh` now runs a copy of the file from its output directory.
- Claims 1 to 4 then held. Claim 5 didn't hold for one to two of the longest requests in each run, a different set each time. One request, `chainbad-100`, was 8% slower in all three runs. The check had been given a thread of its own. It now stays on the caller's thread, whose heartbeat count is started again.
- The runs that the report counts are of the final code. A request that is more than 100 ms slower is run again with `ONLY`, three times, and all results are given.
