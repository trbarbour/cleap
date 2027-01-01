# Protocol of step M211A

Written before the changed command was asked the recorded requests.

`#logic_neg_find` itself is asked, and its whole reply compared letter by letter with a record. The records were compared with full counts that don't use Lean (`scripts/m211/measure.py tables`, and the steps before).

1. `check.py new DIR`: step M211's 1,377 requests, and its 233 questions about a recommended number or its neighbour. The reply is the one of the study's private command.
2. `check.py lines DIR`: step M198A's 2,089 lines. None says "isn't read", so every one stays.
3. `check.py plain DIR`: the 1,818 plain requests of steps M170, M174 and M143A, against the texts that step M202A recorded. Every one stays.
4. `check.py time DIR`: step M211's sample of 176 requests, in one process with nothing else running, four rounds. The times are laid beside those of the study, which were taken on another day. A request that is more than 100 ms slower than the command was before is named in `scripts/m211/summary.txt`; one that is more than 100 ms slower than in the study is named here.

**One difference is allowed.** Where an alternative uses only some of the names before it, the study's command said "unknown 1". Now the unknowns get the names that the user wrote (`M178Find.usedUnknowns`). So a reply may differ from the record in that: each `unknown N` is another name, the same one everywhere in the alternative. Any other difference fails the step.
