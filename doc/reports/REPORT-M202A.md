# Report M202A: `#logic_neg_find` reads names that have unknowns of their own

This puts step M202 into `#logic_neg_find`, by Tim's choice "Add it, as a second attempt" of 31 December 2026 (02:01 UTC). Base: main 941d0ff9. Rules fixed before the run: `scripts/m202a/PROTOCOL.md`. Records: `scripts/m202a/data`; tables: `scripts/m202a/summary.txt`.

## Result

In `let y := (let z := free; z ≤ 7 &> z); y + y` the unknown `z` belongs to the value of `y`. The command now searches such queries. Of 187 requests about them **117 more are answered, none is lost and none is wrong**. **A request that had an answer before takes as long as before**: 109 ms
(medians), and the same text, for all 47.

## 1. What changed

- **The second attempt.** The command reads a query as before. If it can't be read, or it stays undecided and has an alternative that isn't read, then the same query is read with the unknowns, guards and choices of its names in front (`NegFind.front`).
- **What is known is kept.** If the second reading gives an alternative the same rows, it isn't searched again (`M178Find.again`). Only the new alternatives are.
- **Nothing new is trusted.** The kernel is asked for the command's statement about the moved query together with the statement that both queries have the same results (`M202Front.same_front`). `Target.prove` makes every such claim, in place of four copies.
- If one of Lean's limits stops the second reading, what the first one found stays.
- The private `#m202_find` is gone.

## 2. Replies

| Requests | Number | Outcome |
| --- | --- | --- |
| step M202's | 187 | 164 answered, before 47; each ends as in step M202 |
| recorded, steps M170 and M174 | 877 | the same text for each; heartbeats +1.0% |
| recorded, step M143A | 941 | the same text for each; heartbeats +0.0% |

All 175 texts of the search were read back and are right. 15 have other words than step M202's private command: the alternatives that are read as they were written come first now, so another result may be shown.

Three requests in older tests had stayed open and have a result now: `inner` in `M178Tests`, for one value also in `M179Tests`, and `hidden` in `M190Tests`. All are right.

## 3. Times

All 187 requests, medians of three quiet repeats.

| How the request ends, before and now | Requests | ms before | now | before again | slowest tenth from, before | now |
| --- | --- | --- | --- | --- | --- | --- |
| open, now a result | 66 | 207 | 180 | 204 | 802 | 205 |
| open, now none | 51 | 160 | 159 | 164 | 801 | 231 |
| a result, with the same text | 47 | 109 | 109 | 108 | 125 | 126 |
| open, with the same text | 12 | 158 | 177 | 159 | 339 | 337 |
| open, but more is told | 11 | 736 | 856 | 743 | 769 | 899 |

- **All together** take 34.7 s in place of 56.1. Step M202's private command took 39.1 s.
- **Nine are more than 100 ms slower**: `m190 two_MAH(2) 51` 164 ms, `two_AHM(2) 51` 156, `none_MH(30)` 138, `two_HMA(2) 51` 125 and `two_AMH(2) 51` 122 stay open, and the kernel also checks now that the alternative with the name has no such result.
  `names unequal(1)` 106, `unequal(1) 4` 105, `unequal(1) 6` 103 and `unequal(2)` 102 are answered now. The command differs from itself by up to 44 ms. Tim was told of ten, by 103 to 227 ms.

## 4. Limits

- A name that only a `match` asks for stays where it is, since a guard may be moved only if every result needs the name. A `match` in a name's value isn't read either.
- `(changing := x)` doesn't say how `x` has to change for such a query, and the reply says that it isn't read.
- Steps M181's, M186's, M193's and M197's private copies of the search make the first attempt, and the second only where nothing of a query is read as it was written.
