# Protocol of step M217A

Written before the changed command was asked the recorded requests.

`#logic_neg_find` itself is asked, and its whole reply compared letter by letter with a record. Every reply has to be the same; one that isn't fails the step.

1. `check.py new DIR`: step M217's 1,912 requests (step M211's are among them), and its 51 questions about a recommended number or its neighbour. The records were compared with a truth that doesn't use Lean (`scripts/m217/measure.py tables`).
2. `check.py lines DIR`: step M198A's 2,089 lines.
3. `check.py plain DIR`: the 1,818 plain requests that step M202A recorded.
4. `check.py time DIR BEFORE`: the eight requests of step M217, and its sample. `BEFORE` is a checkout of the main that this step starts from, built. One process at a time and nothing else running, two rounds in each process; the processes go before, after, after, before. Medians of the four times of a side. Every request that is more than 100 ms slower is named, also in the first time of each process.
5. `check.py low DIR BEFORE`: three requests of step M212 that had lost their result at low limits after step M211A, asked with `maxHeartbeats` from 5,400 to 12,000. A stop by the limit, an open reply and a result are counted apart.
6. `check.py four DIR BEFORE`, added after the run of 4: the four requests that it named as slower, five rounds in each of eight processes, in the same order twice.
