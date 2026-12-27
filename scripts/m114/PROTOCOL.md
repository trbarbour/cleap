# Step M114: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-928.md`, M114. Tree: main 9bae6434 with `Cleap/Bridge/M114Keep.lean`. When this was written `M114Tests` had passed, and nothing had run on the streams below.

**The question:** a system changes, and after each change step M52's driver is asked for the same order. When it has found that there is no solution, what is worth keeping for the next
systems: the names of the used rows, the derivation as it was written, or the derivation without what isn't used? Or nothing, and step M53 runs each time?

## The streams

| Set | What |
| --- | --- |
| `fresh`, `unit`, `sparse`, `difference` | the requests of step M35, which earlier steps have used as well |
| `later` | 1,000 requests of the shape of `sparse` and 1,000 of `difference`, from a new seed (114). **Held out: I look at none of its results before the report's rules are applied** |
| `long` | 1,000 requests with 6 to 8 unknowns and 9 to 13 guards, two thirds of them differences of two unknowns and the others with three coefficients of 1 or -1 |

**Requests with a row that can't hold by itself are left out**, because there is nothing to derive there. An edit can make such a row, and then it stays.

A stream is the request and two rounds of changes. A round has one change of each class in an order from a fixed seed, and at the end the dropped row comes back.

| Class | The change | Given to the program as |
| --- | --- | --- |
| `bound` | a named number: one constant that isn't 0 is drawn, and all rows with this number, or with it on the other side, change by the same 1 or 2 up or down | other rows |
| `weaker`, `stronger` | the constant of one row is 1 or 2 smaller or larger | other rows |
| `drop` | one row goes | this row goes |
| `new` | a row of the next request with as many unknowns | a row more |
| `order` | the rows in a random order | other rows |
| `factor` | one row times 2 or 3 | other rows |
| `back` | the dropped row | a row more |

The classes are equally frequent because I chose them so. The order takes out all unknowns but the first, from left to right. The limit is 200 rows.

## The ways

| Way | "No solution" is kept as | And a derivation is |
| --- | --- | --- |
| `fresh` | nothing. Step M53 runs on all rows, and its last rows are looked at once | step M88's translation, with shared rows |
| `nothing` | nothing. Ordinary replies are kept as in step M105 | not asked |
| `parents` | the rows that are used (step M105) | found again on these rows alone, or on all rows if that finds nothing |
| `whole` | the derivation about all rows | the kept one, worked out again |
| `small` | the derivation without unused lines and rows | the kept one, worked out again |

All but `fresh` use step M105's stream for everything else. What is kept is worked out at the first change that isn't a row more.

**Two requests:** `reply`, only whether there is no solution, and `shown`, where after each change without a solution a derivation for the rows of that moment is asked for.

## The measures

1. **Coverage**: moments that are known to have no solution, for each way. For each class: how often the evidence is carried over, among the moments before which `parents`, `whole` and `small` all had
   evidence. For `weaker`, `bound` and `drop` apart: whether a changed row was used, by the names in `parents`.
2. Why a derivation was lost: a row that isn't found, or the end holds. **For `small` and `whole` with the rows found, the verdict must be the same** (`small_verdict`).
3. Numbers kept: those in the rows and lines.
4. Derivations that `fresh` and `parents` can't show.
5. Time of the compiled code for each change, median of five runs with the ways in turn, for each set and class.

**Checks:** `nothing` must have step M89's reply in every moment. Two ways that both have an ordinary reply must have the same. Where a way says "no solution", a search through small numbers must find none. All
derivations are accepted by their type.

**The rules**, for all six sets, times summed over a set:

- `small` is recommended over `whole` if it knows at least as many moments and takes at most 2% more time for `reply` in every set.
- **For replies**, `parents` is recommended over `small` if it takes at most 90% of the time in every set and knows at least 98% of the moments. If it's the other way round, `small`. Otherwise I say what each is for.
- **For derivations**, `small` is recommended over `parents` if it takes at most 90% of the time for `shown` in every set.
- **Keeping anything** is recommended over `fresh` for a request if the recommended way takes at most 90% of its time in every set.
