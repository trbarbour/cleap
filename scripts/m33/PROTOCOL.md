# Step M33: what is compared, fixed before anything was timed

Brief: `doc/TASK-LEAN-AFTER-588.md`, M33. Base: main b5119ef4 (e246aad5 with the planning documents). The author of this comparison also wrote step M27, so the
requests, the limits, the measures and the rule for the recommendation are written down here first, in a commit of their own. Nothing had been run on these
requests then, not even for its answers. Later changes are listed at the end, with their reason.

## The ways

| Way | What runs | Its limits, in its own units |
| --- | --- | --- |
| `table` | what the replies of `#logic_neg_table` compute: the command's sources of results, then its checker with the request's own table | none |
| `elim` | step M27: pairs, then the elimination of the guards; for a value, then the elimination with its equation | 500 rows at a time, 500 combinations and numbers to 10^9, for each of the two |
| `bound` | step M30 on the same rows | 8 rounds, 1,000 simplex steps, 60 facts |
| `elim-bound`, `bound-elim` | the second only where the first has no answer | those of each |

The units can't be converted into one another. A combination makes one row from two; a simplex step changes every row. So the limits are the ones that REPORT-M27 and
REPORT-M30 advise, and the work is reported for each way in its own units.

## The requests

- **Client:** every request that the checked-in files under `Cleap/` make of a generated table, taken from their text by `client.py`: 333 lines, before equal ones are
  dropped. Requests that aren't closed terms where they stand are left out. They include requests outside the grammar, which the finders must refuse. **These are examples and tests of
  this repository. No file records what users ask**, so nothing here measures that.
- **Generated:** the six files of `cases.py`, whose docstring describes them. `corpus.sha256` has their digests.
- Set E (`regression`) is there to notice losses. It takes no part in the recommendation.

## The measures

1. **Answers** (`m33 replies`): each way on each request. Answers by the kind of evidence, misses by their reason, overlaps, and the requests where one way is alone.
   Whether both finders read the same rows is compared on each request. All evidence is checked on the term by the type of the reply, and again in Python for the generated
   sets.
2. **Compiled search** (`m33 time`): one first run and then 5 repeats of each way for each request, in a changing order. Median of the repeats; over requests the median, the 99th percentile
   and the most. One process at a time.
3. **Kernel**: each piece of evidence that `elim` or `bound` found on a client or generated request (without E), as a theorem about the request, once. On the sample below also the whole search inside
   the kernel.
4. **A whole command, cold**: for the sample a new Lean process that reads the request, searches, and adds the theorem. Wall time, peak memory and the bytes of the `.olean`
   file beyond one without the theorem. Three times, in a changing order of the ways.
5. **Memory of the search alone**: a whole set in one process per way.

**The sample**: in each set but E, for each pair (kind of `elim`'s reply, kind of `bound`'s reply), the first two requests in the order of the file. If a request takes a way more than 60 seconds in 3 or 4, it is
reported as over 60 seconds.

## The rule for the recommendation

Both orders answer the same requests (`inTurn_perm`), so only cost and evidence can decide. In this order:

1. A way that gives an answer that contradicts another is an error, and there is no recommendation.
2. If the command alone answers everything that the finders answer, on client and generated requests, keep the command as it is.
3. Otherwise compare the two orders by the median and by the 99th percentile of search plus the kernel's check of its evidence, on client requests and on each of `narrow`, `wide` and `equalities`. The order that is
   better by a fifth or more in most of these eight comparisons goes first.
4. If neither is, the finder that alone answers more requests of these four sets goes first, since the second is then asked less often.
5. With fewer than 50 client requests inside the grammar where the command has no answer, the recommendation is provisional, whatever the numbers say.

Whether a finder is asked before or after the command's own checker is a second question. For it the time of `table` is reported beside the others, and no rule is fixed.

## Changes after this was fixed

The requests, the limits and the rule haven't changed. `Prove.lean`, `cold.py`, `summary.py` and `run.sh` were written after the first answers were seen, as measures 3 to 5 describe
them. The evidence for set E was checked by the kernel as well, which measure 3 leaves out. The theorem `elimAny_ended` was restated, which changes no program.

**After the review of PR 642** the way `table` was corrected, since it wasn't today's command in three points: it ignored a query's own hints or checker, it didn't search the
alternatives of a term with choices for any result, and the kernel's work was left out where the command finds nothing. Undefined inputs are now left open too, as the command does.
`m33_command` has the kernel compare `table` with the generated command on every client request, apart from answers that the file itself supplies. The answers for the client requests
were made again, all times of the compiled search and the memory of whole sets too, and measure 4 for `table` with its own runs of the request alone (`cold-table.tsv`). There a request that
passed 60 seconds once wasn't run again. The runs of the finders in `cold.tsv` are the first ones. The finders, their requests, their limits and the rule are as they were.

**After the second review** measure 4 for `table` is called a lower bound: the kernel confirms the answer there, and the command confirms its full status, with the reasons for a miss.
`#logic_neg_show` itself was timed on the client requests of the sample (`show.tsv`), where a generated command exists.
