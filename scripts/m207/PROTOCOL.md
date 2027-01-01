# Step M207: depth and editor behaviour of one computation

`#m203_one` is step M203's repaired computation, unchanged. Since step M203A it is the check of `#logic_neg_confirm`, with the check before in reserve for a stop at the depth. `#m203_before` is the command until then. Sections 1 and 2 run the computation alone. Base: main cad34b50.

## 1. Depth

`Depth.lean` makes requests in which one thing grows and the rest stays small: lines, lines in a chain, rows of the request, rows that one line adds up, and unknowns in a row. For each it finds the least recursion depth at which the kernel accepts the check, for the check before, for step M203's with the trees that it chooses, and for the same with trees of the least depth that holds everything, and of 1, 4 and 8 more. Sizes are 1 to 65 with both sides of each power of two, and then larger ones. Limit: 1,024 levels.

**Seen before this was written**: the sizes to 65, and sums of 1,019 to 1,022 rows. Depth is no time, so there is nothing to hold out. The claims are checked on the sizes that came after.

1. What the trees hold, and how deep they are, adds at most one level for each level of a tree.
2. The first failure at Lean's ordinary limit of 512 is a sum in one line. Sums of 1,021 and 1,022 rows lie on its two sides.
3. Step M203's large requests stay under 128.

## 2. A second check after a stop

`Fallback.lean` is a copy of the command's check that gives the check before its turn after **every** stop, also at the heartbeat limit and the memory limit. It is for this comparison only. The kernel doesn't show its count of heartbeats, so the program finds the least limit at which each check accepts, to an eighth, by trying. On 24 of step M203A's long and dense requests and its new ones, both checks then get that limit, half of it, wrong evidence, and an interruption. **Seen before this was written**: four of the requests.

4. Evidence that is refused stays refused, and an interruption is thrown on, in the command and in the copy.
5. The check before needs a higher limit than the faster one everywhere, so a second check after a stop at the heartbeats accepts nothing. Then the command needn't try it there.

A stop at the memory limit isn't made here.

## 3. An editor

Step M195's program, with `#m203_before` and `#m203_one`, at 100 days, 10 exams and 13 exams: hover text and definition at the same places, uses of each constructor, and six edits with the wait until the server has checked the file.

6. The same hover, definition, uses and messages everywhere. A control without this information differs.
7. After an edit the wait for `#m203_one` is shorter for each of the three.
8. Where a client gives lists or pairs another meaning, both commands follow it (`M207Tests`).
