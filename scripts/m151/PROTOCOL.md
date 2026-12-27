# Step M151: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-1147.md`, M151. Tree: 087b1f36 with `Cleap/Bridge/M151Names.lean`. When this was written `M151Tests` had passed. The programs had been tried on step M142's 40 trial requests, and on
the five recorded streams of step M142 in which `both` lost what `names` knew. There the new ways had lost nothing. No other request had been run in the new ways.

**The question:** step M142's `both` keeps names and a derivation, and when an edit takes the names it goes on with the derivation alone. What does it gain, and what does it cost, to read the names off the
derivation then? And if rows only come or get stronger, is it better to work the names out at once or when they are wanted?

## The streams

Step M142's seven sets and all their streams, unchanged (`scripts/m142/cases.py`), so that its lost moments come back. And new for this step, held out:

- **the set `drawn`** (seed 151): 500 requests with 4 to 6 unknowns, 7 to 12 rows and coefficients from -6 to 6, for all kinds;
- **the kind `rise`**, for all sets: 16 edits, each of which makes one row stronger. With step M142's `grow` (8 edits, a row more and a stronger one in turn) it is the comparison of late and at once.

The kinds `turns`, `seeds`, `edit`, `grow` and `rise` have at most 200 rows, `turns` and `seeds` also at most 20.

## The ways

| Way | What is kept |
| --- | --- |
| `fresh`, `names`, `how`, `both` | as in step M142 |
| **`regain`** | `both`, but names that an edit takes away are read off the derivation |
| `shared` | the same, and if there is a derivation at the first moment, the names are its rows from then on. Step M109's names aren't worked out |
| `late` | `regain`, but the outcome of step M53 is kept until an edit or a derivation wants the names (step M125) |

Who asks, the replay by step M23's check inside the time, the median of five with the ways in turn, the small objects and the memory are as in step M142. Yes or no (0%) and certificates (10%, 100%) are never added up.

## The measures

1. **Agreement**: as in step M142. Also: the new ways never have a derivation without names, and at 0% `late` and `regain` know the same after the same runs (`turn_forced`). A failure ends the run.
2. **The lost moments**, one by one: where `names` knows and `both` doesn't, does `regain` know, and has it a derivation?
3. **Growth of the evidence**: the bits of the largest number in a derivation of `regain` and in its names, when made, and the most until it is gone. *(Made precise after the review: factors and divisors count too, and a derivation is gone when the edit loses it, even if another is found at once.)*
4. Work, time, objects, tails and memory as in step M142; the memory also if nobody has asked.

## The rules

For `turns`, `seeds` and `edit` with 200 rows, on the sums of each of the eight sets (24 ratios), if nothing else is said.

- **R1 to R3, R6**: step M142's, unchanged.
- **R4, one way for all**, for `both`, `regain` and `shared`: at most 1.02 of `names` at 0%, 1.02 of the better of `names` and `how` at 10%, 1.05 of `how` at 100%.
- **R5, the tail**, for each way by itself: the 95th percentile against `fresh` at most 1.10 where `fresh` takes 0.1 ms or more, and no stream loses 100 ms.
- **R7**: no more requests without a derivation than `names`, for each way. **This rule can fail for a good reason**: a way that knows more contradictions can have more without a derivation. They are counted apart.
- **R0**: a second run gives the same counts and objects, and each ratio in a rule within 0.03.
- **N1, nothing is lost:** at no moment, in no part, does `regain` know less than `names` or than `how`.
- **N2, it costs nothing:** `regain` takes at most 1.02 of `both`, at each rate.
- **N3, `shared` instead of `regain`** if it takes at most 1.00 of its time at 100% in each set, and knows no less.
- **N4, late instead of at once for rows that only get stronger:** in `grow` and `rise`, `late` takes at most 0.95 of `regain` at 0% and at most 1.02 at 10% and 100%, and R6 holds for it.
- **N5:** no number in a derivation has more than 64 bits.

`regain` is recommended instead of `both` if N1, N2 and R4 to R6 hold for it. N3 and N4 decide only between its variants. No command keeps anything through edits, and whether one should isn't decided here.
