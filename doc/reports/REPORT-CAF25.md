# CAF25: a line each minute from the quiet Agda jobs, tried on copies

1 January 2027 · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` (PR 1699) · Brief: CAF25 in [`doc/TASK-AGDA-CA38.md`](https://github.com/trbarbour/cleap/pull/1701) · [Trace](../trace/CAF25.md) · Everything is under [`agda/caf25/`](../../agda/caf25/)

## 1. Results and recommendation

1. **The reporter works and changes nothing else.** With and without it, the three parts said the same words and ended with the same status on success, refusal, a silent child, a killed child, messages of 600 kB and cancellation: 54 of 54 cases with a stand-in for Agda, and the real `routes`, `clients` and `generator` once as they are and `routes` once with a wrong expected answer.
2. **It tells slow from stalled.** Each line gives the modules finished, how many of them since the last line, the last one with its age, and each program at work with its file and the processor time it got since the last line.
3. **It costs 24 ms of processor time a line**, so nothing that can be measured in a job of minutes.
4. **Since CAF24 no mark is reached**: 3,645 files of 3,900, and no job of 1,600 seconds in seven new runs. But one study job took 1,547, and three of the seven had a longer one than nine tenths of the forecast. The margin is thinner than CAF24 said.

**Recommendation: adopt the change that `python3 agda/caf25/trial.py patch` prints**, as a small PR of its own to `agda/scripts/check.sh`. It adds one function and the line that starts it. No workflow, limit, root or repeat changes. **The way back** is to revert that commit: nothing else reads the lines. It isn't adopted here.

## 2. What a line says

From the real run, shortened ([`real.txt`](../../agda/caf25/recorded/real.txt) has all 15; the trial asks every 20 seconds, the proposal every 60):

```
progress after 142 s: 156 modules finished, 2 since the last line, the last one 1 s ago: route-erased-cubical/…/src/Link/Alike.agdai;
  agda 16 s in route-cubical: src/Controls.agda; agda 15 s in route-cubical-compatible: src/Controls.agda; …
```

| What one sees | What it means |
| --- | --- |
| Modules go on, each program gets most of a processor | ordinary work |
| No module, but processor time near the clock's | one slow proof; the file is named |
| No module, and little processor time for all | a slow or overloaded machine |
| No program at work, or 0 s for all | something waits: stalled |

**How it knows.** It only looks. Agda and GHC leave a file for each finished module under the check's temporary directory, and `/proc` has the programs below the script with their processor time. So neither Agda's output nor how the script calls it is touched.

**What I decided against.**
- A bare timer: it can't tell stalled from slow, as the review says.
- Letting Agda's output through, by `tee`: a pipe changes whose exit status counts, and the parts read that output as evidence. That risk is in the check itself.
- The loop of `caf3/shares.py`, which reports processor time each minute: it starts one command and waits for it, and here three parts run inside one shell script. It also doesn't say what is finished.

**How it ends.** The script stops it on exit and waits for it, before the temporary directory goes. If the script is killed and can't do so, the reporter ends by itself at its next line, since its parent is gone.

## 3. The trial

`trial.py faults` runs the landed script and the changed one side by side on copies, with a line each second ([`faults.txt`](../../agda/caf25/recorded/faults.txt)). Compared are the exit status, standard output, and standard error without the lines of progress. Names of temporary directories, process numbers and the script's own line numbers are left out.

| Case | Landed and changed |
| --- | --- |
| Success | 0, the same words |
| Refused where it should be accepted; accepted where it should be refused; Agda killed | 1, the same words |
| 600 kB of messages, with the expected words and without | 0 and 1, the same words |
| A child asleep for 4 s, one that works for 4 s, one that sleeps and then refuses | 0, 0, 1; asleep shows 0 s of processor time and busy its seconds |
| A child that doesn't bury its own dead child at once | 0, and the lines go on |
| INT, TERM, HUP or KILL, to the script alone and to all of it | the same status; one and a half seconds later as many processes are left as before |
| The reporter is killed, fails, is missing, stops at a fault of its own, or is stuck | a good study passes, a bad one fails |
| Controls: an exit that hides the failure, a reporter that doesn't miss its script, lines on standard output | all three are seen by the trial |

After every ordinary end no process was left and the output was closed at once. Four things to know:

- **Killing the script alone leaves its parts running**, also today: three processes in the trial. With KILL the reporter is a fourth, until its next line, which is a minute at the most.
- **Codex found two faults in my first version.** A process that had ended but was still listed stopped the reporter for good, which the fifth row now covers. And the cancelled cases counted from the start of the script, so that on a slow machine they met its copying. Now they wait for the first call of Agda.
- **A hang-up sent to all of it** makes bash say "Hangup" in some runs and not in others, in the landed script too (5 of 8 each). The trial leaves that line out.
- **Each line is cut at 1,000 characters**, so that many programs can't flood the log.

The real parts ([`real.txt`](../../agda/caf25/recorded/real.txt)), all three at once on four processors: 309 seconds without it and 323 with it, and 310 and 280 in an earlier pair, which is noise. With a wrong expected answer `routes` failed with the same four lines both times.

## 4. The jobs since CAF24

Seven runs from 1 January 03:37 to 19:56 UTC that CAF24 doesn't have ([`runs.txt`](../../agda/caf25/recorded/runs.txt), [`against.txt`](../../agda/caf25/recorded/against.txt)). All passed and none was started again. Seconds, medians with the least and the most:

| | CAF24's 37 | Of them from 3,600 files on | Seven new |
| --- | ---: | ---: | ---: |
| Files | 3,458 to 3,637 | 3,607 to 3,637 | 3,637 to 3,645 |
| Longest study job | 1,289 (1,201 to 1,453) | 1,318 (1,274 to 1,453) | 1,346 (1,231 to 1,547) |
| Longest share of the roots | 1,151 (829 to 1,250) | 1,210 (1,029 to 1,231) | 1,276 (1,102 to 1,417) |
| `routes` | 320 (258 to 1,536) | 332 (272 to 365) | 301 (264 to 379) |
| `clients` | 187 (159 to 235) | 174 (167 to 228) | 209 (162 to 220) |
| `generator` | 157 (123 to 178) | 149 (125 to 178) | 138 (125 to 168) |
| Longest wait for a machine, not in the times above | 261 (7 to 983) | 19 (7 to 168) | 21 (14 to 364) |

- **The median fits the forecast, the tail doesn't quite.** CAF24's forecast for 3,637 files was 1,329 seconds in the median and 1,424 at nine tenths. Three of seven runs were over the latter (1,445, 1,473 and 1,547), where one is expected. By the forecast, 1,547 or more happens in 0.6% of the runs. With the new runs in it the forecast stays as it is: 1.0% at 1,600 seconds or more after one more round and 6% after two. I take those as the least to expect.
- **It is the machines, not a new slow proof.** `studies5` was the job of 1,547 and of 1,473. In the 14 runs from 3,600 files on it always had the same directories, and took 945 to 1,547 seconds.
- **The second share of the roots** was the longest in six of the seven, which was in no share's favour before. At 1,417 seconds it is still far from the limit. If that goes on, a newer `cost.tsv` evens the shares out, as in CAF23.
- **Waiting** passed a minute in three of the seven.

So CAF24's marks stay: 3,900 files, or 1,600 seconds in a study job or a share. Since the tail is longer than calculated, the second may well come first, and the 17 study jobs of CAF24 are then the next step.

## 5. Limits and open points

- Seven runs, five of them with the same files. They say little about the tail.
- The reporter hasn't run in CI, since that would be a live change. Seen only there: how GitHub's log shows the lines, and its own way of cancelling a job.
- No machine was really stalled. Asleep and busy children stand for it, and a slow machine was not made up.
- A job whose machine stops altogether prints nothing more. Then the last line says when.
- Assumed: Agda writes a module's interface when it has finished it, and Linux's `/proc`. If either changes, the lines get poorer and the check stays the same (section 3, the reporter's own faults).
