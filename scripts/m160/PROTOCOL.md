# Step M160: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-1201.md`, M160. Tree: c0e7d49f with `Cleap/Bridge/M160Fewer.lean` and `Cleap/Bridge/M160Replay.lean`. When this was written the theory was proved, and the program had been tried on the first 40
streams of 8 files (`turns`, `edit`, `recast` and `adds` of the sets `fresh` and `coarse`). It had shown that the new ways always have a derivation, which is a theorem, and that `kept` knows more than `shared` in `recast`. No
times had been compared.

**The question:** step M151's `shared` knows in 343 moments that there is no solution and has no derivation. What are these moments? Is it better to keep a checked derivation once someone has asked, or only what is needed to
find it again? What does each cost?

## The streams

All of step M151's (`scripts/m151/cases.py`), unchanged, so that its 343 moments come back. New for this step:

- **the set `coarse`** (seed 160): 500 requests with 3 to 5 unknowns, 6 to 10 rows of two or three unknowns, and no coefficient 1 or -1, so that conditions on remainders are common;
- **the kind `adds`**: 16 rows more, one after the other. Nothing ever takes anything away. With `grow` and `rise` it is the comparison of late and at once;
- **the kind `recast`**: 16 edits. Three of four write a row with a factor and larger coefficients, so that it says at least as much in other numbers. The fourth makes a row weaker. This is where names stay and new searches fail.

At most 200 rows, for `turns` and `seeds` also at most 20.

## The ways

| Way | What is kept |
| --- | --- |
| `fresh`, `names`, `how`, `both` | as in step M142 |
| `regain`, `shared`, `late` | as in step M151. **`shared` is the baseline** |
| **`kept`** | the named old rows. From the first question on a derivation about old rows, with their places |
| **`rebuilt`** | only the named old rows. For each question the search runs on them again |

Who asks (0%, 10%, 100% of the moments), the replay by step M23's check inside the time, the median of five with the ways in turn and the small objects are as in step M142. Yes or no (0%) and certificates (10%, 100%) are never
added up.

## The measures

1. **Answer, support and replay, each by itself**: who knows that there is no solution, about how many rows that is, and who has a derivation, with its lines and its largest number.
2. **The moments of `shared` without a derivation**: does a new run show the contradiction? Then it stands beside a condition on remainders. If not, the names have outlived the search.
3. Work, time, objects and tails as in step M142.
4. **Memory** for a contradiction at the start, as in step M142, and after 8 and 16 edits of `edit`, if nobody asks and if someone always does.

## The rules

For `turns`, `seeds` and `edit` with 200 rows, on the sums of each of the nine sets (27 ratios), if nothing else is said. The words of R0 to R7 and N1 to N3 are the old ones.

- **R1:** at 0%, `names` takes at most 0.90 of `fresh`.
- **R2:** at 0%, `names` takes at most 0.95 of `how`.
- **R3:** at 100%, `how` takes at most 0.90 of `names`.
- **R4, one way for all**, for `both`, `regain`, `shared`, `kept` and `rebuilt`: at most 1.02 of `names` at 0%, 1.02 of the better of `names` and `how` at 10%, 1.05 of `how` at 100%.
- **R5, the tail**, for each way by itself: the 95th percentile against `fresh` at most 1.10 where `fresh` takes 0.1 ms or more, and no stream loses 100 ms.
- **R6:** at most 10 KB for a contradiction in each set.
- **R7:** no more requests without a derivation than `names`, for each way.
- **R0:** a second run gives the same counts and objects, and each ratio in a rule within 0.03.
- **N1, nothing is lost:** at no moment, in no part, does `regain` know less than `names` or than `how`. The same for `kept` and `rebuilt`. *I expect it to fail as in step M151, against `how`: that keeps a derivation from the start.*
- **N2, it costs nothing:** `regain` takes at most 1.02 of `both`, at each rate. The same for `kept` and `rebuilt`.
- **N3:** `shared` takes at most 1.00 of `regain` at 100% in each set, and knows no less.
- **K1:** whoever asks about a known contradiction gets a derivation, with `kept` and with `rebuilt`. This is the theorem `always`, and a failure ends the run.
- **K2:** at no moment, in no part, does `kept` know less than `shared`. For `rebuilt` this is reported only.
- **K3:** `kept` and `rebuilt` take at most 1.02 of `shared`, at each rate.
- **K4, keep it or find it again:** `kept` takes at most 1.02 of `rebuilt` at 10% and at most 0.95 at 100%.
- **K5, memory over the stream:** after 8 and after 16 edits at most 1.10 of `shared`.
- **K6:** no number in a derivation that is shown has more than 64 bits.
- **K7, only stronger and never asked:** at 0% `late` takes at most 0.95 of `shared`, for `adds`, `grow` and `rise` each by itself.

**`kept` is recommended as the next baseline** if K1, K2, K3 and K5 hold and it misses none of R4 to R7 that `shared` meets. If K4 fails, `rebuilt` is recommended in its place under the same conditions without K2, since it keeps less.
No command keeps anything through edits, and whether one should isn't decided here.

## Changed afterwards

- After the first two runs: in `evidence.py`, the moments of `shared` where a new run finds something are counted in two parts.
- After the review: in `recast`, a row that couldn't hold gets the factor alone. Before, it became weaker in 734 of 47,796 edits, against the plan above. That kind was measured again, twice. No rule was changed.
