# Report: step I42 (a stalled download, told from a refused one)

25 December 2026 · Claude for Timothy Barbour · Brief: "I42" in `doc/TASK-LEAN-AFTER-625.md` · Scripts `scripts/i42/` · Trace `doc/trace/I42.md` · Base: `c353322ba229bb862f5ac0eda121e833d5f614bd`

## 1. Answer

After PR 635 landed, one job of `main`'s run waited 30 minutes for the build store, until the job's limit stopped it. **GitHub's download action already handles a download that stands still: it gives up after 30 seconds without a byte, and tries five times.** I ran the action's own program on a fake clock to confirm it. So the job didn't meet a silent download. Its log fits one that **crawled**: bytes kept coming, never 30 seconds apart, and far too slowly. The action has no limit on the whole transfer.

**The smallest repair is four lines in `ci.yml`**, ready as `scripts/i42/bounds.patch` and not applied. The three job steps that fetch the store get five minutes, and the build job's own download gets three. A crawling store then fails its job after 5 minutes, not 30, with the step's name and the message "The action has timed out." In the build job, the run goes on with `main`'s cache.

**I recommend that patch, and not yet the larger one with retries** (section 5). One download in 1,046 stalled on 25 December. Both are Tim's decision, since they change the workflow.

No workflow, action or pilot file changes in this step.

**Adopted since.** Tim approved the limit on 25 December. `ci.yml` has the four lines of `bounds.patch`, and the pilot tries a batch once more when the store's step ran out of time. Sections 4 and 5 describe the state before that. `retries.patch` isn't adopted.

## 2. What the record shows

The job is `self-test (a)`, number 160157628870, in the first attempt of run 51804608199. Its log has three facts:

| Time (UTC) | Line |
| --- | --- |
| 15:13:57.4 | `Starting download of artifact to: …/store-in` |
| 15:13:57.7 | `Downloading raw file (non-zip) to: …tar.zst` |
| 15:43:39.3 | `The operation was canceled.` |

The second line appears each time the server accepts a request, before any of the body. It appears **once**. If no byte had come for 30 seconds, the action would have begun again after 35 seconds and printed it again.

Section 3.20 of the merge log says that no byte arrived. The log doesn't show that, and the action's program speaks against it. What I can't exclude is a machine that stood still as a whole, so that the 30 seconds were never counted. The log looks the same in that case.

**How long downloads take.** I read the logs of all 1,056 jobs that restore the store, in 300 runs of 25 December (03:12 to 20:36 UTC). The store has about 600 MB.

| | Seconds |
| --- | --- |
| median | 11 |
| 95 in 100 | 39 |
| 99 in 100 | 60 |
| slowest that arrived | 127 |
| the one that stalled | 1,782, stopped |

Of the 1,056 jobs, 1,045 got the store, one stalled, and 10 failed before that download began. In none did the action try a second time. The whole step, with Lean's installation and the replay of the build, took 148 seconds at most.

## 3. What the action does in each case

`scripts/i42/action_replay.py` runs the unchanged program of `actions/download-artifact` v8.0.2 at the commit named in the job's log. A small server on the same machine plays GitHub's part. The clock is replaced: it jumps to the next timer whenever nothing else can happen. A small file stands for the store. The times are the clock's.

| Case | End | After | Requests | Left under the store's name |
| --- | --- | --- | --- | --- |
| served | passes | 0 s | 1 | the store |
| refused (503) twice, then served | passes | 10 s | 3 | the store |
| refused always | fails | 25 s | 5 | nothing |
| connection accepted, no answer | fails | 925 s | 5 | nothing |
| answered, then silent | fails | 175 s | 5 | an empty file |
| silent once, then served | passes | 35 s | 2 | the store |
| half, then silent | fails | 175 s | 5 | half |
| crawls, a piece every 31 s | fails | 175 s | 5 | a piece |
| **crawls, a piece every 29 s** | **stopped by the job's limit** | **1,800 s** | **1** | **part** |
| slow, whole after 116 s | passes | 116 s | 1 | the store |
| cut off once, then served | passes | 35 s | 2 | the store |
| ends early, length not announced | fails | 0 s | 1 | half |
| wrong bytes | fails | 0 s | 1 | the wrong file |

- **Only the crawl gives the log of section 2**: one request, and no end.
- **The action's messages are few.** It prints the reason of a failed try only in debug mode. What a normal log shows is the number of "Downloading raw file" lines and the final error. A refused try prints no such line, a silent or cut one does. So a finished log tells refused from silent, but a crawl shows nothing until it is stopped.
- **A cut is noticed after 30 seconds**, by the same rule as silence, not at once.
- **Wrong bytes aren't fetched again.** The action compares the SHA-256 and fails.
- **No part of a store is used today.** A part can stay on the disk under the store's name, but then the step has failed. The check jobs stop there, and the build job unpacks only after a success.

As a control I raised the action's 30 seconds to 3,000 in a copy. Five of the cases then end differently, so the clock does test that rule.

## 4. How soon anyone notices

A job stopped by its limit is `cancelled`, and so is the whole run, although `all green` says failure. The queue's scripts treat the two endings differently. `test_fetch_store.py` calls them directly:

| | Stopped by the job's limit (today) | Step out of time (with the patch) |
| --- | --- | --- |
| `main`'s own check (`main_checks.py`) | pending, "no verdict"; named only when it is an hour old and the queue is working | **red**, and the queue stops |
| A batch (`batch_pilot.py`) | `cancelled` | `product`: the changes are blamed |

- **On `main` this makes a stall visible at once.** It also stops the queue until someone runs the job again. In the event of 25 December nothing waited, and the job was run again two hours after it had stopped.
- **In a batch the pilot would blame the changes.** It already knows the text of a refused download and would need the text of this one, `The action has timed out.` That is one pattern in the integrator's file. I propose it with the patch, but haven't written it.

That a step out of time is a failure, and not a cancellation, I read in the source of GitHub's runner (`CompositeActionHandler.cs`, for a step inside a composite action). I haven't seen it happen.

## 5. Two proposals

**`bounds.patch`: a limit on the steps.** `timeout-minutes` can stand on a step of a job, but not on a step inside a composite action such as `restore-build`, so it goes on the three steps that call it. Five minutes is twice the slowest of 1,056. The published store's step gets three minutes, against 56 seconds for the slowest of 121. After that the run falls back to `main`'s cache, as for any failed download (K7).

**`retries.patch`: another way to fetch.** It replaces the action inside `restore-build` by `fetch_store.py`:

- each try has 180 seconds for the whole store, and is then killed;
- at most five tries and 600 seconds in all, a third of the job's limit;
- the file gets its name only if its SHA-256 is the one that GitHub recorded;
- every failed try is a warning on the run's page, with its kind, time and size, so a crawl can be told from silence.

| Case | Today | `bounds.patch` | `retries.patch` |
| --- | --- | --- | --- |
| crawls once, then would be served | stopped after 30 min | fails after 5 min | **passes after about 3 min** |
| crawls always | stopped after 30 min | fails after 5 min | fails after 10 min |
| silent once | passes, 35 s | the same | passes, about 185 s |
| silent always | fails, 175 s | the same | fails, 600 s |
| no answer, always | fails, 925 s | fails after 5 min | fails, 600 s |
| refused always | fails, 25 s | the same | fails, about 80 s |
| wrong bytes once | fails | the same | passes, 7 s |

The first column's times are of the download, the 5 minutes are of the whole step. I didn't run the first row with `fetch_store.py`: it follows from "silent once", because one limit on the whole try ends both.

**Why the small one first.**

- One stall in 1,046 downloads is rare. A run has six of these jobs, so at that rate it would meet about one run in 170, though one event can't fix a rate.
- `retries.patch` would replace GitHub's action in every check job. Its real download is untested, because this step may not try it live.
- It adds two API calls for each job, some 120 an hour at the pace of 25 December. All jobs of the repository share a limit of 1,000 an hour.

If stalls come back, `retries.patch` saves the rerun.

**Repeating the whole step isn't a way out.** A second `restore-build` after a failed one would find the modules that the first had compiled. The check that every module came from the build job could then pass wrongly.

**Rollback.** Both patches change only how a run proceeds, and no store, key or format. Reverting the commit is enough.

## 6. Tests of `fetch_store.py`

- **On a fake clock:** the 13 cases of section 3 (`proposal.tsv`), and 20,000 random sequences of answers. No run takes longer than 600 seconds. The store is there exactly when it is whole, and no part is left.
- **With real processes:** a stand-in for `gh` that refuses, hangs, crawls, breaks off or sends wrong bytes, with limits of about a second. Each hanging child is killed.

## 7. Limits

- The cause on GitHub's side is unknown, and one event is little evidence.
- `clocked.mjs` replaces timers inside Node, so it rests on two of Node's internal names. The results are the same with Node 24, which the action uses, and Node 22.
- `shadow.yml` and `audit-full.yml` download the store too. A stall there holds up no landing, so `bounds.patch` leaves them alone.
- The replay ran on Node 24.24.0 and 22 under Linux, on a shared cloud machine. Its times are the clock's, so the machine's speed doesn't enter.
- No fault was injected on the network, and neither patch has run in CI. The first run with one of them is its test.

## 8. To repeat it

```
python3 scripts/i42/action_replay.py       # section 3; fetches the action's program once; needs node; 10 s
python3 scripts/i42/test_fetch_store.py    # sections 4 to 6; 10 s
MYPYPATH=scripts/i42:scripts/i35:scripts/i27:scripts python3 -m mypy --strict scripts/i42/*.py
git apply --check scripts/i42/retries.patch     # and, as bounds.patch is adopted:
git apply --check -R scripts/i42/bounds.patch
```

The table of all 1,056 jobs is in the project's files, `i42/downloads.tsv.gz`.
