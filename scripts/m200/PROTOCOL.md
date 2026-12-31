# Step M200: a second change under a first one, over all alternatives, fixed before the run

Base: 001d87805. Step M183 answers "once `x` is `b`, how does `y` have to change?" for a query without a choice. `M200Seek` answers it for a query with choices, with step M180's rows, search and reasoning over the alternatives. The limits are the command's.

## Seen before this was written

Eleven questions about the four queries of `Cleap/Bridge/M200Client.lean`, to see the texts. After them the words for an alternative that isn't read were changed. None of the questions below about the other queries was asked, and these eleven are asked again.

## The questions

Any result. The first input gets a number from 0 to 12 other than today's, and the second is each other input.

- **ride**, **pairUp** (four alternatives): step M180's points without a result, both orders, two first numbers each, drawn with seed 200.
- **random**, **steps**: step M180's 52 generated queries with 2 to 4 alternatives and a named sum, at their two points without a result, both orders, two first numbers.
- **parcel**, **crates**: sizes and weights or lids, at 30 and at 24 points without a result or fewer, both orders, two first numbers.
- **hard**: one alternative has step M189's equation, which stops both searches. **unread**: one alternative has a `match`. At (8, 1), (9, 4), (12, 1) and (9, 2), (12, 5), (5, 0), both orders, three first numbers.
- **single**: step M183's questions without a choice for `twice`, `cancels`, `seesaw`, `shift`, `crates` and `desk`, in the form with names, every second one.

## Judging, without Lean

Every number of the second input from 0 to 160 (`shift`: 400) is tried by counting, in each alternative by itself.

- **exactly n, by alternative w**: w has a result at n, no alternative has one nearer, and w is the first one that has one there. **enough**, **at least**, **never**, **no change needed**: as in step M180. An open alternative has to be named. One wrong answer is a failure of the step.
- **Written again**: the request with the first number in it is asked by the installed `#logic_neg_find (changing := y)`. Its line has to be the same, but for "with x = b: " before it and the remark on equal distances after it. If it has a result, no change may be needed. `unread` can't be asked again so, because the command says nothing there.
- **The other way round**: each exact number n for the second input is asked back: once the second input is n, how does the first have to change? The answer has to be right too, and in the direction of b it may not be further than b (`reversed`).
- **Without a choice** the line has to be step M183's, letter by letter.
- Wrong answers are made from exact ones: one further, one nearer, another alternative, never. The judge has to notice them, except another alternative that has a result there too.

Counted besides: ties between alternatives and between the directions, and pairs of first numbers in the same direction where the larger change of the first input needs a larger change of the second.

## Times

One process, nothing else running, three rounds in turn: this line, and the installed reply to the request written again. `ride`, `pairUp`, `parcel` and every eighth of `random`. Medians. Every question over 1 second is named.

## Rules

- **Stop and tell Tim** if an answer is wrong or a line differs.
- No command changes in this step.
