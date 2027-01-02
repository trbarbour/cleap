# Report M219: one match with sharing

1 January 2027 · brief: `doc/TASK-LEAN-AFTER-1635.md`, M219 (PR 1702) · base: main at `8c7536463` · trace: `doc/trace/M219.md`

**A query that has a `match` on a `Bool` unknown can be answered by writing it out once for each value, and this is proved to be the same query, in both directions. On 40 generated queries that were kept for the end, 220 of 224 questions got an answer and none was wrong.** But no such query reaches `#logic_neg_find` today: `#logic_graph` refuses it first.

No command changes in this step. The command of the study, `#m219_find`, is private.

## 1. What was missing

No reader of the search reads a `match`. An alternative with one is open, and the table has to answer, if it can. The obvious repair is to replace each `match` by a choice between its branches. That is wrong if the query matches on the same unknown twice, since both must take the same branch:

```
let long : Bool := free
let work : N := (match long with | true => 3 | false => 1)
work ≤ hours &> work + (match long with | true => 1 | false => 0)
```

The results are 1 and 4. With a draw for each `match` there would be 2 and 3 as well.

## 2. One draw

`M219Split.split` writes the **unknown** as the choice of its two values, where it is bound. Each value is an alternative, and there every `match` on the name is the branch of that value (`pick`). Then step M211's reading goes on as before.

- **`split_iff`: the split query has a total value exactly where the query has it, in the same environment.** Both directions, for every query and every value.
- **`split_reading`**: what is said of a changed input is about the split query, together with the proof that each number has a result there exactly where the query as it was written has one. `again`, `again_for`: asked with the number that is enough, the query as it was written has a result, or the requested one. `nearest`: without an open alternative it is the nearest number.
- The unknowns are taken one after the other, from the outside (`cases`). So an unknown that matters only in a branch is split only there. A name that an alternative doesn't need isn't split.
- Only `propext` and `Quot.sound` are used.

A reply says which case each alternative is:

```
hours, for the result 4: exactly 1 more is enough (3), by alternative 2 of 2
here alternative 1 of 2 is the query with long = false
here alternative 2 of 2 is the query with long = true
```

## 3. The cases of the brief (`Cleap/Tests/M219Tests.lean`)

| Asked for | What happens |
| --- | --- |
| The same unknown matched twice | 2 is excluded for the query above |
| **A control that draws twice** | The same query with an unknown for each `match` says that 2 is a result. `not_same`: a query with two draws isn't the same query, so a reply from it would have no proof |
| An unused branch | It has a guard that can't hold, and is excluded by it. An unknown that nobody looks at is not split |
| Shadowing | An inner `b` and an outer `b` give four cases, `b` and `b#2` |
| A name in one alternative of two (step M211A) | Only the alternative that needs it is split: three alternatives, not four |
| **A ninth alternative** | The limit of the command is eight. With nine nothing is split, and the first alternative is still excluded, or gives its result |
| The changed input on the source | Each number that a line names is asked again on the query itself |

A later reading is taken only if it reads one more alternative and loses none. So an answer that the command's own two readings give isn't touched.

## 4. Generated queries (`scripts/m219`)

One or two `Bool` unknowns outside, a name with a `match` and often with unknowns of its own, guards in branches, and names used again. The truth is a loop over the values of the unknowns, which knows nothing of alternatives. Lines about a change are compared with all numbers up to 24.

| | Queries | Requests | Read with cases | Answered | Open | Wrong |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Seed 1, used for repairs | 6 | 31 | 31 | 31 | 0 | 0 |
| Seed 2 | 40 | 216 | 171 | 212 | 4 | 0, after the truth was corrected |
| **Seed 3, held out** | 40 | 224 | 197 | 220 | 4 | **0** |

- Each of the eight open questions is about one of two queries with more than eight alternatives.
- Of 130 questions of seed 3 about a change, 32 got the nearest number, 94 "no number helps", and 4 nothing.
- **Seed 2 first had 18 faults, and the error was in my truth.** It worked out every name, also those that the query doesn't use. The language is lazy: a name without a value does no harm where it isn't needed. `M219Tests.idle` is such a query. As the truth was changed after a look at seed 2, seed 3 was made for the verdict.
- Seed 1 showed a gap in the first version, which took all unknowns at once: a name that is used only in a branch stayed unread.
- A reply takes 0.9 s in the middle, 2.6 s at the ninth tenth and 5.0 s at most (seed 3, three processes at once). There is nothing to compare it with.

## 5. The first thing that is missing

**`#logic_graph` refuses a query with a `match` on a `Bool`** (`#logic_pairing`: only recursions and matches on one number). Every request to `#logic_neg_find` starts from that graph, since the table behind it is made from it. So the split can't be tried on a request of the command, and it wouldn't help a user yet. The study reads the query's own source
(`source%`) with its parameters as inputs, and has no table behind it.

To offer this, one of two things has to come first:

1. `#logic_graph` learns a `match` on a `Bool`. Then the table exists too.
2. The command accepts a request without a table, as `#m219_find` does. That is a new form of a public command, and so a question for Tim. I don't ask it now: no user's query with such a `match` is known.

If either comes, the reading here can be used as it is.

## 6. Limits

- Only `Bool`, and only an unknown with a name. A `match` on a comparison, on a pair or on another name for the unknown (`let c := b`) stays unread. The same idea fits a `match` on a number with a case for 0 and one for `p + 1`. That wasn't tried.
- An unknown inside a branch is read but shown as `unknown 1`.
- Each unknown doubles the alternatives, and there are at most eight. A query over that limit isn't split in part.
- Which case an alternative is, and the names, are outside the proof, as in the command. `origins_length` proves only that there is one origin for each.
