# Report M201: how much is excluded where an alternative's result is a sum

Brief: `doc/TASK-LEAN-AFTER-1508.md`, M201. Base: main 001d8780. Rules fixed before the run: `scripts/m201/PROTOCOL.md`; numbers: `scripts/m201/summary.txt`. A study: no public command changes.

`#logic_neg_show (explaining)` says of a query with a choice how much the table's evidence excludes. If one alternative's result is `x + x`, it says nothing: "not every alternative's evidence can be read". The private `#m201_show` reads sums of up to two unknowns too.

## 1. Result

- **All 66 gaps are explained**, and no explanation is wrong. Each was read back and compared with every choice of numbers up to 16.
- **Of 691 requests with evidence for alternatives, all are now explained**; before it was 281. The words of those 281 haven't changed.
- **An explanation of a sum takes 87 ms** (median; 95 of 100 within 132, slowest 135), on top of a reply of 164 ms.
- **Three limits**: where the table has no evidence, nothing is said (section 4). About a quarter of the new explanations, 109 of 410, say less than is true. A query without a choice whose result is a sum is still not explained.

## 2. The 66 gaps

They are two queries whose second result is `x + x`: `M180Client.ride` (47) and `M180Client.boxes` (19). The part that couldn't be read was always that alternative.

| Evidence for `x + x` | `ride` | `boxes` | What was missing |
| --- | --- | --- | --- |
| `outsideImage`: an odd number is no double | 30 | 9 | the evidence is about this one value; a statement about others needs the plan of the sum |
| `valueGuard`: the only `x` for this value fails a guard | 17 | 10 | step M191's reader takes a single unknown as the result |

## 3. How it works, and why it is sound

1. **The plan** (`M170Value.planOf`, the reader of `#logic_neg_find`) turns an alternative into rows: a coefficient for each unknown. `x + x` and `let same := x; x + same` give 2 for `x`; `x + y` gives 1 and 1 (`M201Tests.read_apart`). So a shared occurrence can't be taken for two.
2. **A tree for the rows** comes from step M191's search or, if two unknowns share the value, from a case for each number of the first (`shareTree`). The search isn't trusted.
3. **The check** (`explainSum`) runs in the kernel on the query itself. A leaf that uses "the result is at most `m`" excludes `m` and less; one that uses "at least `m`" excludes `m` and more; one with both is refused. The tree excludes what every leaf does, and the query what every alternative does.
4. **The guards that are shown are enough**: the check is made on the alternative with the other guards left out (`only`), and `only_derives` says that this loses no result.
5. **Each guard has its place in the query**: `place_there` proves that the place named is a guard of the original term. Guards after a name and before the choice are counted too (`later`, `before`).

`pieces_ok` is the statement about the original term, for every number in the reported part. `M201Tests.six_excluded` applies it to a query. Axioms: `propext` and `Quot.sound`.

For `opposed 4 2` and 6, where the query is `4 ≤ a &> a + a <|> a ≤ 2 &> a`, the text is:

```
how much is excluded: 6 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 6 or less, by guard 1:
  guard 1: 4 ≤ a
  ...
alternative 2 of 2: none is 6 or more, by guard 1 (guard 2 of the query):
  guard 1: a ≤ 2
```

## 4. The requests

| Set | Requests | With evidence for alternatives | Explained before | Now |
| --- | --- | --- | --- | --- |
| step M191's | 819 | 347 | 281 | 347 |
| `opposed`: opposed exclusions | 117 | 60 | 0 | 60 |
| `beside`: `x + y` beside `x + x` | 117 | 35 | 0 | 35 |
| `twin`: another name for `x`, beside `x + y` | 117 | 48 | 0 | 48 |
| `before`: a guard before the choice | 117 | 52 | 0 | 52 |
| `partly`: the second result adds a `match` | 117 | 87 | 0 | 87 |
| `named`: `3x`; `many`: three unknowns | 234 | 0 | 0 | 0 |
| `later`: a guard after a name (added after the freeze) | 117 | 62 | 0 | 62 |

- **Not enough evidence**: for `named` and `many` the table has none, and the text says so. This is the first thing missing.
- **Partly outside**: `partly` is explained although the plan can't read its second result, since that alternative's guards leave no result at all.
- **Requests without evidence for alternatives** have a result, are unanswered, or ask for any result. They keep their words.
- **Refused**: a piece of evidence missing or one twice, 820 of 820. `M201Tests.refused` has wrong trees: exchanged, too small a multiplier, both rows of the value, a row that isn't there, a guard left out.
- **The judge notices wrong explanations**: 1,044 of 1,044 that claim too much, 410 of 410 with an alternative left out, 408 of 408 with two exchanged, 287 of 287 with a wrong place.
- **Less than is true**, 109: 104 of them exclude the number alone where everything on one side of it (99) or on both (5) is no result either; the other five name one side where both hold. An odd number, for example, is no double, and that evidence is about nothing else.

`later` was added after the first run, since none of the 1,638 fixed requests needs a guard after a name. It is counted apart in the summary.

## 5. Times

50 requests, five rounds, one process alone.

| Requests | Reply, ms | Step M191's part | This one | 95 of 100 | Slowest |
| --- | --- | --- | --- | --- | --- |
| 28 explained now | 164 | 2 (only a reason) | 87 | 132 | 135 |
| 22 with no evidence for alternatives | 118 | 1 | 1 | 1 | 1 |

**Over 100 ms**: `before 0 = 7` 135, `before 2 = 6` 132, `before 4 = 5` 121, `twin 5 = 9` 104. In these two unknowns share the value, with a case for each way.

## 6. Recommendation

`#logic_neg_show (explaining)` should use this for a choice, as it did step M191's in step M191A: the user asks for the explanation, and today gets 2 ms of "can't be read". This is a change to a public command, so it is a question for Tim.

What stays open, in this order: evidence from the table for sums like `3x` or three unknowns; the same for a query without a choice.
