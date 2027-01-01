# Report M211A: `#logic_neg_find` says how an input has to change where names have unknowns of their own

1 January 2027 · decision: Tim's choice "Add everything" on the card that followed step M211 · base: main at `89e97f478` · trace: `doc/trace/M211A.md`

**`#logic_neg_find` now does the three things that step M211 tried.** Each was open, or nothing was said, before.

1. **How an input has to change, where a name has its own unknowns and guards.** `twice` gives `y + y` for some `y` from 3 to `size`:

   ```text
   #logic_neg_find (changing := size) twice.replyAny (Request.any (twice.input 1)) …
   size: exactly 2 more is enough (3)
   ```

2. **A name that is used after a choice**, as in `let team := (let n := free; 1 ≤ n &> n ≤ seats &> n); team + team <|> team + 1`. Both the plain reply and the line about `seats` are there now.
3. **A number that is enough, where the table had to answer** because another alternative can't be read. `coins` with the sum 11 (`M190Tests`) said only that the fast search hadn't answered. Now: "sum: exactly 1 more is enough (12), by alternative 1 of 2; exactly 1 less is enough (10), by alternative 1 of 2".

Lean's kernel checks each statement on the query as the user wrote it.

**One thing was added on the way.** Where an alternative uses only some of the names before it, its unknowns now have the names that the user wrote. Step M211 called them "unknown 1" there.

## What changed in the code

- The second reading writes the alternatives out first, and moves what the names have in front for each one by itself (`M211Each.each`). It is made only if the first reading leaves something open. The reply and the line about a change share it.
- `M198Seek` decides what is said after the table's answer. If the table hasn't decided today's number either, the line says so first.
- The study's private command `#m211_find`, its module and its parameters in the public command are removed. `M211Tests` asks the public command.

## Evidence

`scripts/m211a/check.py`, with its protocol fixed before the run, asks the command itself and compares whole replies with records, letter by letter. The records were compared with full counts without Lean.

| Recorded requests | Number | The same | Only better names | Different |
| --- | ---: | ---: | ---: | ---: |
| Step M211's | 1,377 | 1,347 | 30 | 0 |
| Its numbers and their neighbours, asked directly | 233 | 227 | 6 | 0 |
| Step M198A's lines | 2,089 | 2,089 | 0 | 0 |
| Plain requests of steps M170, M174 and M143A | 1,818 | 1,818 | 0 | 0 |

So step M211's result holds for the command: of 1,131 requests about a change, 840 get a complete line, 33 before, and none is wrong.

**Six replies of the older tests changed.** Three now have a line with a number (`M190Tests`, `M198Tests`, `M202Tests`). Three still have none, and say "isn't read for this query" in place of "is only said where the fast search answers" (`M171Tests`, `M180Tests`, `M188Tests`).

## Time

The code is step M211's, so its times should hold: a new line about a change takes 394 ms in the middle, 165 before, at most 978 ms more. The command itself was timed on step M211's sample of 176 requests, medians of four rounds, ms:

| Kind | Requests | Before step M211 | Step M211's command | This command |
| --- | ---: | ---: | ---: | ---: |
| `(changing := need)` | 132 | 256 | 508 | 598 |
| plain | 44 | 147 | 152 | 176 |

The first two columns are from 31 December. **The last is about 17% higher, and that seems to be the computer on the day**: 24 requests that the second reading doesn't change were slower by 18% too, and the other 152 by 16%. After division by 1.18 one request is more than 100 ms above the study: `m190 two_HAM 3 20`, 1,368 and 1,482 ms. As measured, 52 are; `scripts/m211a/summary.txt` names them. `scripts/m211/summary.txt` names the 125 that step M211 found more than 100 ms slower than before it. 117 of these have a new or a complete line; seven plain ones lose 102 to 164 ms and say the same.

## What still isn't read

- A `match` in an alternative or in the value of a name, and a name that only a `match` asks for (`M211Tests.only`). The reply comes from the table, and the line is "how it has to change isn't read for this query" if no other alternative is read.
- More than eight alternatives (`nine` in `M180Tests`).

**Two printed replies in `scripts/lu12/OWN.md` are wrong after this step**: the command now answers `evening`, and names a number of seats for `teams`. The guide's owner changes them right after this lands. All other 75 steps of the guides print what they say (`scripts/lu8/session.py run`).
