# Step M142: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-1033.md`, M142. Tree: b19ded70 with `Cleap/Bridge/M142Edits.lean`. When this was written `M142Tests` had passed, and the programs had been tried on 40 requests drawn for that
(`cases.py DIR trial`), which are not in the sets below. There `how` took about 15% more time than `names` where nobody asks, and 40% less where someone always does; the 95th percentile of R5 was above 1.10 for some, with one run of each. The thresholds were written before that and stay. No request below had been run.

**The question:** a system of guards changes, and step M53 finds after some edits that there is no solution. What should be kept of it, if a derivation to replay is asked for never, sometimes or always?

## The streams

| Set | Requests |
| --- | --- |
| `fresh`, `unit`, `sparse`, `difference`, `mixed`, `later` | step M125's, the first 500 of each |
| `held` | drawn for this step (seed 142) and held out: 4 to 7 unknowns, 8 to 14 rows of two or three unknowns, coefficients from -3 to 3, 500 |

Requests with a row that can't hold by itself are left out, and no edit makes one.

| Kind | The edits | At most so many rows |
| --- | --- | --- |
| **`turns`** | 20: four times these five, each time at one place. The row gets weaker by 1 or 2; it goes; the row that is there now gets stronger; the old row is put in its place; the other row comes back at the end | 200 and 20 |
| **`seeds`** | 16: four times these four. A row that follows from two others (their sum, divided and rounded) comes at the end; another row gets weaker; it is itself again; the row at the end goes | 200 and 20 |
| `edit` | 16, step M125's eight classes twice | 200 |
| `grow` | 8, `add` and `stronger` in turn | 200 |

Step M130's own displaced seeds are in `Cleap/Tests/M142Tests.lean`. The order is step M125's: all unknowns but the first. The limit of 20 rows makes step M53 stop early, so that a seed or a row
more can cost a new run its answer.

## The ways, and who asks

| Way | What is kept | A derivation, when someone asks |
| --- | --- | --- |
| `fresh` | nothing. Step M53 runs after every edit | from the outcome |
| `names` | the names of the rows (M125's `eager`) | right after a run from the outcome, else by step M53 on the named rows alone. It isn't kept |
| `how` | a derivation about the named rows (M114's `short`), from the first moment on | from the kept one, without a run |
| `both` | the names, and the derivation as soon as someone has asked for one | from the kept one if there is one |

**Two workloads, never added up:** `0%`, only yes or no. And certificates, at 10% or at 100% of the moments. The start is a moment too. At 10% stream number `j` asks at moment `i` if `j + i` is a
multiple of 10, for all ways alike. Who asks gets a derivation about the rows **of that moment**, and replays it with step M23's check. **That replay is in the time of each way.**

## The measures

1. **Agreement** at every moment: each derivation is accepted, there is none without a contradiction, and every way knows what `fresh` knows. A failure ends the run.
2. **Lost answers:** contradictions that some way knows and another doesn't. **Requests without a derivation**, although there is known to be no solution.
3. **Work:** runs on all rows, by class of edit.
4. **Time** of the compiled code for a stream with everything asked, median of five, the ways in turn. **Small objects** once.
5. **Memory:** the growth of the process with 100 states for each request at its start, less the growth with only the replies; and the numbers in what is kept. For `both` as if someone had asked.

## The rules

For `turns`, `seeds` and `edit` with 200 rows, on the sums of each set (21 ratios for each rule). `grow` and the limit of 20 are reported only.

- **R1, keep something for yes or no:** at 0%, `names` takes at most 0.90 of `fresh`.
- **R2, names for yes or no:** at 0%, `names` takes at most 0.95 of `how`.
- **R3, a derivation for certificates:** at 100%, `how` takes at most 0.90 of `names`.
- **R4, one way for all:** `both` takes at most 1.02 of `names` at 0%, 1.02 of the better of the two at 10%, and 1.05 of `how` at 100%.
- **R5, the tail:** where `fresh` takes 0.1 ms or more for a stream, the 95th percentile of each way against `fresh` is at most 1.10 (all sets together), and no stream loses 100 ms.
- **R6, memory:** at most 10 KB for a contradiction in each set.
- **R7, no answer lost:** `how` and `both` leave no more requests without a derivation than `names`.
- **R0, it can be repeated:** a second run gives the same counts and objects, and each ratio in a rule within 0.03.

`both` is recommended if R1, R4, R5, R6 and R7 hold. Without R4, `names` for yes or no if R1 and R2 hold, and `how` for certificates if R3 holds. No command keeps anything through edits today, and whether one should isn't
decided here.
