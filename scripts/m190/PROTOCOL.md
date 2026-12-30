# Step M190: a query with choices where an alternative isn't read, fixed before the run

Base: 9af8c368. `#logic_neg_find` gives a whole query with choices to the table if one alternative isn't a plain list of guards with a sum as its result. `#m190_find` searches the alternatives that are read, with the command's search, limits and
shares of time. A result is checked by the kernel on the query as it was written. Without one the table is asked, as before, and the message says what is known of each alternative.

## Seen before this was written

16 requests of two queries (`easy_ABM` and `easy_HAB`, without the bound on `b`), asked for any result and for a value. **The table had an answer wherever the search found one.** So the easy queries can show time only, and the set `hard` was added,
where the readable alternative is an equation or shares a number between two unknowns. No request of it was tried. No time was looked at.

## Requests

243 about 45 queries (`measure.py`, which also writes them as Lean). Every alternative has a letter. Read: `A`, `B` easy; `E` an equation; `S` a shared number; `T` a trap whose search stops at its limits. Not read: `M` a match as the result; `G` a match
behind a name that a guard uses; `H` an unknown bound inside the value of a name.

1. **easy** (144): `A`, `B` and one of `M`, `G`, `H`, in all six orders. Inputs where `A` has a result, only `B`, only the unread one, and none or almost none; and four values.
2. **hard** (48): `E` or `S` with one unread, in both orders.
3. **stops** (18): `T`, `A` and `M` in all orders.
4. **two** (24): `A` and two unread, in all orders.
5. **Controls** (9): no alternative is read, or there are nine. The text must stay.

The truth is worked out in Python from all numbers up to 60, without Lean, and every text of the search is read back and compared with it: names, numbers, alternative and guards.

6. **Recorded requests**: steps M170's and M174's 877 and step M143A's 941, both ways, each once.

Times: 1 to 5, the command, the new one, and the command once more to show the noise. One Lean process, nothing else running, three repeats, which is first changes. Medians, and heartbeats.

## Rules

- **Stop and tell Tim** if a reply is wrong, or an answer of the command is lost.
- A recorded request with another text is named. A query without a choice, or with all alternatives read, must keep its text.
- Each request more than 100 ms slower (median) is named.
- **Fallback cost**: what the new command takes more where the table is asked in the end. The private command reads such a request twice, which an adopted one wouldn't, so this is an upper bound.
- The orders of the same alternatives are compared: each difference in what is answered is named, for the command and for the new one.
- It is worth proposing only if it gains answers, loses none, and the median fallback cost is at most 100 ms. No command changes in this step.
