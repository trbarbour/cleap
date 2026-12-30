# Report M202: names that have unknowns of their own

Brief: `doc/TASK-LEAN-AFTER-1508.md`, M202. Base: main 001d8780. Rules fixed before the run: `scripts/m202/PROTOCOL.md`; numbers: `scripts/m202/summary.txt`. A study: no public command changes.

In `let y := (let z := free; z ≤ 7 &> z); y + y` the unknown `z` belongs to the value of `y`. `#logic_neg_find` doesn't read such a query, and gives it to the table. The private `#m202_find` moves the unknowns and guards of a name in front of the query,
`let z := free; z ≤ 7 &> let y := z; y + y`, and reads and searches that as the command does.

## 1. Result

- **117 more requests are answered** of 187 new ones: 164, before 47. None is lost, and no reply is wrong.
- **Every request about a query that is wholly in scope is answered.** The 23 that stay open have a `match` in the way, or nine alternatives.
- **Such a reply takes about as long as the table took to say nothing**: 183 ms, before 213, where there is a result, and 161, before 169, where there is none (medians). In the slowest tenth it is 215 to 239 ms, before 760 to 829.
- **What it costs elsewhere**: 19 ms where the text stays open as it was, and 71 to 82 ms where the command had an answer already (section 5).
- **All 1,818 recorded requests keep their text.**

## 2. Why this is sound

**`M202Front.front_iff`: a query has the same total results before and after the move**, whatever the query is. The kernel is asked for the command's own statement about the moved query together with `Same`, which says this of the two queries at the request's
input. So the reply is about the query as it was written, and nothing new is trusted.

- **Scope.** The rest of the query was written without `z` in sight. As it now stands under `z`, each of its variables is moved one place out (`Ren.skip.lift`). Variables are positions, not spellings, so an outer `z` can't be captured.
- **Freshness.** Each `free` that is written gives one unknown. If `y` is used twice, both uses have the same `z`: 7 isn't a result of `twice`. If two names each have a `z`, there are two unknowns: 7 is a result of `two`. A reply calls them `z` and `z#2`.
- **A guard may be moved only if the name is needed.** This was the one thing I hadn't expected to matter. Names are lazy: in `let y := (guard; …); 5` the guard doesn't count, as nothing asks for `y`. In front of the query it would. So
  `needs` tests whether every total result asks for the name, `needs_total` proves the test right, and any other name stays where it is. `M202Tests.lazyName` proves that the move would change the results there. An unknown and a choice could always be moved.
- The number of alternatives doesn't change (`count_front`), so the limit of eight is tested before the move.

## 3. The requests

34 queries, 187 requests. The truth is worked out in Python from the query as written, with a loop for each name and without moving anything. All 175 texts of the search were read back against a second description: names, numbers, alternative and guards are right.

| Set | Requests | Answered before | Now | s before | s now |
| --- | --- | --- | --- | --- | --- |
| one name, used once, twice or in guards | 24 | 0 | 24 | 3.0 | 2.5 |
| two names with a `z` each, or one inside the other | 24 | 0 | 24 | 3.3 | 4.7 |
| shadowing, an outer unknown, the same spelling beside | 18 | 2 | 18 | 3.1 | 2.4 |
| a choice in the value, a `match` beside, an unneeded name | 18 | 3 | 14 | 5.1 | 3.9 |
| step M190's queries with such a name, in all orders | 91 | 42 | 84 | 40.4 | 22.9 |
| controls outside the scope | 12 | 0 | 0 | 2.4 | 2.6 |
| all | 187 | 47 | 164 | 57.3 | 39.1 |

The controls, a `match` in the value, a name that only a `match` asks for, and nine alternatives, keep their text word for word.

## 4. Times

| How the request ends, before and now | Requests | ms before | now | before again | slowest tenth from, before | now |
| --- | --- | --- | --- | --- | --- | --- |
| open, now a result | 66 | 213 | 183 | 198 | 760 | 215 |
| open, now none | 51 | 169 | 161 | 169 | 829 | 239 |
| a result, with the same text | 32 | 108 | 179 | 108 | 127 | 196 |
| a result, now with another witness | 15 | 118 | 200 | 118 | 136 | 213 |
| open, with the same text | 12 | 173 | 192 | 173 | 318 | 311 |
| open, but more is told | 11 | 683 | 882 | 707 | 795 | 930 |

**Slower by more than 100 ms**: ten requests. `m190 two_HMA(2) 51` 227 ms, `two_HAM(2) 51` 167, `two_MAH(2) 51` 156, `two_MHA(2) 51` 144, `none_MH(30)` 121 and `choice partner(2) 20` 106 stay open, and the kernel now also checks that the alternative with the name has no
such result. `names unequal(1)` 127, `unequal(2)` 123 and `unequal(1) 6` 105 are answered now. `m190 easy_HAB(2)` 103 had an answer already. The command differs from itself by up to 134 ms.

The recorded requests take 1.0% (877) and 0.0% (941) more heartbeats.

## 5. The loss that an adopted version should avoid

47 requests had an answer before, by another alternative. The study moves the names first and searches afterwards, so these take 71 to 82 ms longer for nothing. The other order would search the alternatives that can be read at once, and move the names only if
that doesn't settle the request. Then these replies stay as they are, words and time. I haven't built or timed that.

## 6. The first thing that is missing

**A name that only a `match` asks for** (`outside unsure`), and **a `match` in the value** (`outside value`). The first needs a test of `needs` for each branch, the second a reader for `match`. A choice inside a `match` isn't covered either, nor `(changing := x)`.

## 7. For Tim

Should `#logic_neg_find` read names that have unknowns of their own? I recommend it, in the order of section 5: it answers every request about such queries here, loses none, and the frozen rule is met (new answers, no loss, 19 ms where the text stays).
