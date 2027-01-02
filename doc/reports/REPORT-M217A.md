# Report M217A: `#logic_neg_find` with the faster second reading

2 January 2027 · decision: Tim, 1 January, "Use the faster reading" · study: `doc/reports/REPORT-M217.md` · base: main at `f697371cd` · trace: `doc/trace/M217A.md`

**All 5,870 recorded replies are the same, letter for letter. The eight requests that step M217 was about take 24 to 308 ms less, and two requests that had lost their result at low limits have it again.** No request is repeatably more than 100 ms slower.

## What changed

`#logic_neg_find` reads a query a second time with the unknowns, guards and choices of its names in front. `M202Front.front` writes that query. Of every name it asked whether the query needs it, and the kernel went through the whole query for the answer, again in every proof. The answer matters only if the value of the name has something to move. So `front` now looks at the value first.

**That is the whole change: one condition in one definition.** The result is the same query, which step M217 proved for its private copy (`quick_eq`). Every theorem about `front` holds with the same statement, and one proof needed one line more.

Gone are the private command `#m217_find`, the copy `quick` and the theorems that only said that the copy agrees. `M217Quick` keeps the proved test for a second reading that can't help. The command doesn't use it: it would save about 25 ms on queries that can't be read anyway.

## Replies

`#logic_neg_find` itself was asked, and the whole reply compared letter by letter with the record (`scripts/m217a/check.py`).

| Requests | Number | The same | Different |
| --- | ---: | ---: | ---: |
| Steps M211 and M217 | 1,912 | 1,912 | 0 |
| Recommended numbers and their neighbours, asked directly | 51 | 51 | 0 |
| Step M198A's lines | 2,089 | 2,089 | 0 |
| Plain requests of steps M170, M174 and M143A | 1,818 | 1,818 | 0 |

## Low limits

Step M220 found three requests where step M211A had changed the lowest limit that is enough. They were asked with `maxHeartbeats` in steps of 200, up to 9,000 for the first and 12,000 for the others.

| Request | Has its result from, before this step | Now |
| --- | ---: | ---: |
| `second_held0_easy` | 8,400 | 5,800 |
| `second_held3_easy` | not up to 12,000 | 8,600 |
| `second_held0_named` | 11,000 | 11,000 |

Before step M211A the first two had it from 6,000 and 9,310 (step M220's figures). So both have it again, a little sooner than then. No limit that was enough before this step has stopped being enough. Lean's default limit is 200,000, so none of this is seen in ordinary use. Step M220A, which follows, changes how much of the limit the late check may use, and runs step M212's whole grid on both changes together.

## Time

The checkout before this step and the new one, four processes in the order before, after, after, before, two rounds in each, nothing else running. Medians of the four times, ms:

| Request | Before | Now |
| --- | ---: | ---: |
| `two_HMA 2`, for 51 | 1,163 | 1,036 |
| `easy_BHA 2`, for 51 | 514 | 301 |
| `two_AMH 2`, for 51 | 1,335 | 1,027 |
| `easy_BAH 25`, any | 478 | 254 |
| `easy_AHB 2`, for 51 | 466 | 275 |
| `hard_SH 8`, for 13 | 424 | 257 |
| `easy_HAB 2`, for 12 | 340 | 208 |
| `outside value 1`, for 1, a change | 253 | 229 |

Step M217's sample, ms (middle, ninth tenth, longest):

| Requests | | Before | Now |
| --- | ---: | ---: | ---: |
| A change | 149 | 655, 1,861, 2,140 | 624, 1,354, 1,664 |
| Plain | 46 | 181, 379, 630 | 179, 316, 562 |

All requests of one round together take 140 and 142 s before, 112 and 116 s now.

**Four requests looked more than 100 ms slower**, three in the medians and two in the first times (one in both): `after third 7`, for 8 (104 and 116 ms), `idle_match 3`, for 2 (114), `both_match 3`, any (105) and `second 6`, for 3 (122, first times). Two processes of the same version also differ that much, in 31 and 37 of the 203 requests. So these four were asked again, five rounds in each of eight processes (`check.py four`):

| Request | Before: middle of twenty, first times | Now |
| --- | ---: | ---: |
| `after third 7`, for 8, a change | 861, 847 | 790, 719 |
| `idle_match 3`, for 2, plain | 538, 574 | 569, 561 |
| `both_match 3`, any, a change | 234, 228 | 241, 259 |
| `second 6`, for 3, a change | 401, 458 | 403, 379 |

None of them is more than 31 ms slower then. A second such run had all four faster now, by 2 to 78 ms. Step M217 measured both versions in one process, and found none of its requests more than 100 ms slower either.
