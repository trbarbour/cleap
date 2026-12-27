# Report: step CA30O (two adjacent pages make one)

27 December 2026 · Claude for Timothy Barbour · Brief: CA30O in `doc/TASK-AGDA-CA30.md` · Builds on [CA29O](REPORT-CA29O.md) · Trace [`doc/trace/CA30O.md`](../trace/CA30O.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` · Sources [`agda/clients/CA30O/`](../../agda/clients/CA30O), [`agda/test/refused/CA30O/`](../../agda/test/refused/CA30O), [`agda/ca30o/`](../../agda/ca30o)

## 1. Answer

**Two adjacent pages are exactly the page that one longer request would give.** The rows are put one after the other. The next number and both flags come from the second page alone. This is proved for every equation, fuel, start and both lengths (`pages-join`).

**The second page has to start with the number that the first one returned.** The start plus the length that was asked for is wrong as soon as the first page isn't full.

**Checking the longer page once isn't faster.** For twice 100 rows both ways take 0.055 ms, since they check 201 and 202 rows. They differ in what they notice:

| | Each page checked | Longer page checked once |
| --- | --- | --- |
| The rows, next number and flags that come out | Right, proved | Right, proved |
| Notices a wrong flag on the first page | Yes | No. The flag isn't used |
| Notices another split of the same rows | Yes | No |
| Says which page is wrong | Yes | No |
| The first page can be used before the second arrives | Yes | No |
| Second page for another fuel, twice 100 rows | 0.032 ms | 0.005 ms, no row is checked |

**I recommend checking each page.** It costs one more row.

## 2. The same empty page for another question

With x + 2 y = 4 and fuel 5 there are three answers. After a page with all three, the next one is empty: no rows, next number 3, nothing more, cut. For fuel 4 it is the same page, and also for x + 2 y = 5. Only the label tells them apart, and `join` refuses both (`other-fuel`, `other-equation`). Without labels this would go unnoticed in 26,600 of the pairs in section 5.

## 3. What is proved

`o` is the search's answers and status. Statements 1 to 4 hold for any `o`, the others for the generated search.

| | Statement | Name |
| --- | --- | --- |
| 1 | **Two adjacent slices make the longer slice,** with label, rows, next number and both flags | `pages-join` |
| 2 | After a page, one without rows has the same next number and flags | `nothing-wanted` |
| 3 | If nothing follows a page, every further page is empty and nothing follows it, whether the search was cut or has ended | `nothing-follows` |
| 4 | Pages are put together only if they have the same query, and the second starts at the returned number | `only-adjacent` |
| 5 | Two accepted pages make the longer slice, and that would be accepted | `accepted-join`, `longer-accepted` |
| 6 | Both ways take every right pair | `one-by-one-right`, `all-at-once-right` |
| 7 | What either way gives out is the longer slice | `one-by-one-slice`, `all-at-once-slice` |
| 8 | What passes one by one passes at once | `one-by-one-passes` |

"The same query" is the equation, both bounds and the fuel.

## 4. Controls

All hold by `refl`, for both ways to check. The query is x + 2 y = 4, x up to 4, y up to 2, with answers (4 , 0), (2 , 1), (0 , 2) for fuel 5. The search ends with 6.

| Case | Start and lengths | Longer page | Name |
| --- | --- | --- | --- |
| A row is left, cut and ended | 0, 1 + 1 | 2 rows, next 2, more | `more-left` |
| Cut, and no row left. Ended, and no row left | 0, 2 + 2 | 3 rows, next 3, none | `none-left` |
| Length 0 first, second, both times | 1, 0 + 1, 1 + 0, 0 + 0 | next 2, 2, 1, more | `no-length` |
| The first page isn't full | 0, 4 + 2 | next 3, not 4 | `not-full` |
| Past the end | 7, 2 + 2 | no rows, next 7, none | `past-end` |
| A gap, and a row twice | | Refused | `gap`, `row-twice` |
| Another split, and wrong flags on the first page | | Refused one by one, accepted at once | `other-split`, `false-flags` |

Agda also refuses the empty page for another fuel (`OtherFuel`), and a second page that starts at the length asked for (`StartAfterLength`). Each has an accepted neighbour in its file.

## 5. Compared with an independent model

[`run.py`](../../agda/ca30o/run.py) finds the answers by trying all pairs within the bounds. **1,339,416 requests agree,** for 446,472 pairs of pages: 34,344 right ones, half by arithmetic and half from the generated search, and the rest with one or both pages changed.

- **Every right pair gives the longer slice.**
- **47,686 pairs pass at once and not one by one.** Mostly the first page's flags are wrong, or the split is another one. The longer page is right in all of them.
- **Starting at the length that was asked for** is wrong for 11,151 of 17,172 questions.

## 6. Counted and measured

Rows checked, by GHC's counting, for x + 2 y = 2000 from number 300 on:

| Pages | One by one | At once |
| --- | --- | --- |
| 50 rows, then 50 | 102 | 101 |
| 50 rows, then none | 52 | 51 |
| None, twice | 2 | 1 |
| The second row is wrong | 2 | 2 |
| The second page is for another fuel, or starts a row late | 51 | 0 |
| The second page has 300 rows too many | 51 | 0 |

CA29O proves that a check of a page looks at no more than one row beyond the length asked for. That applies to each check here.

Times for one request, the median of seven rounds. There are 499,999 answers, and the first page starts at number 400,000.

| Pages | One by one, ms | At once, ms |
| --- | --- | --- |
| 5,000 rows, then 5,000 | 2.90 | 3.00 |
| 100 rows, then 100 | 0.056 | 0.055 |
| 1 row, then 1 | 0.0043 | 0.0038 |
| No rows, twice | 0.0036 | 0.0029 |
| 100 and 100, wrong at row 2 | 0.012 | 0.016 |
| 100, then 100 for more fuel | 0.032 | 0.0046 |

The times include making both pages by arithmetic, which is the same for both ways. Every output was compared. Each process answers 20 to 2,000 requests. Starting takes 0.19 ms, live data are at most 0.93 MB. Limits of 60 s and 4 GB weren't reached. Ranges and allocation are in [`table.txt`](../../agda/ca30o/table.txt), live data in [`memory.txt`](../../agda/ca30o/memory.txt), counts in [`recorded.txt`](../../agda/ca30o/recorded.txt), samples in [`raw.csv`](../../agda/ca30o/raw.csv).

## 7. Limits

- **The checks are for CA29O's equation,** x + (p + 2) y = t. Statements 1 to 3 hold for any list of pairs.
- **Two pages.** More follow by putting one after the other, since the result is a page again. That isn't written down as a theorem of its own.
- **Pages for different fuels are never put together,** since more fuel can bring further rows.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca30o/run.py record'`, then `measure 7 agda/ca30o/raw.csv` and `memory` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca30o/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca30o/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Check each page as it arrives, and then use `join`.** It needs no further check (`accepted-join`).
2. **Ask for the next page with `after`,** which takes the returned number and the same query.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
