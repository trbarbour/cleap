# Step M202: names that have unknowns of their own, fixed before the run

Base: 001d8780. `#logic_neg_find` reads a query as rows of guards. If a name's value has an unknown of its own, as in `let y := (let z := free; z ≤ 7 &> z); y + y`, the query, or the alternative with it, isn't read. `#m202_find` then reads the query with
the unknowns, guards and choices of its names in front, by the same readers, and searches it with the same limits. The kernel checks the command's statement about the moved query, and that both have the same total results at the input.

## Seen before this was written

`Cleap/Tests/M202Tests.lean`: 19 requests of six queries, of the kinds `twice`, `two`, `hidden`, `beside`, `idle` and `value` below but with other guards. No request below was tried, and no time was looked at. The queries of set `m190` are those of step M190 with
its alternative `H`, whose results with `#logic_neg_find` are known from there.

## Requests

187 about 34 queries (`measure.py`, which also writes them as Lean).

1. **name** (24): one name, used once, twice, or in guards; an equation over two unknowns of one name.
2. **names** (24): two names each with a `z`, a name that uses another, a name inside a name.
3. **scope** (18): a `z` inside that hides an outer one, an outer unknown used inside, an alternative beside with the same spelling.
4. **choice** (18): a choice inside the value, a `match` beside, and `idle`: a name whose guard can't hold and that no result needs.
5. **m190** (91): the queries of step M190 with `H`, in all its orders.
6. **outside** (12): a `match` in the value, a name that only a `match` asks for, nine alternatives. The text must stay.

The truth is worked out in Python from the query as written, with a loop for each name and without moving anything. Every text of the search is read back and compared with a second description, of the moved query: names, numbers, alternative and guards.

7. **Recorded requests**: steps M170's and M174's 877 and step M143A's 941, both ways, each once.

Times: 1 to 6, the command, the new one, and the command once more to show the noise. One Lean process, nothing else running, three repeats, which is first changes. Medians, and heartbeats.

## Rules

- **Stop and tell Tim** if a reply is wrong, or an answer of the command is lost.
- A recorded request with another text is named.
- Each request more than 100 ms slower (median) is named.
- **Cost outside**: what the new command takes more where the text stays. The private command reads such a request twice.
- It is worth proposing only if it gains answers, loses none, and the median cost outside is at most 100 ms. No command changes in this step.
