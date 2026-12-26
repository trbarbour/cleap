# Protocol of step M86: the check of a point under a limit

Brief: `doc/TASK-LEAN-AFTER-811.md`, M86. Tree: `01be3ec8`. Written before the comparison was run. Before that, on a busy machine, I had seen that the kernel takes seconds for `Nat.log2` from 30,000 digits on, and 30 ms for `bits` at a million.

## The questions

1. What does the limit cost where the numbers are short, and what where they are long?
2. What does it save where it stops the check?
3. How fast does the kernel measure a length?

## What is timed

The kernel's time for one equation by reflexivity, with the numbers in binary in the statement. The shape is step M50's `chain`: `m ≤ a`, `a ≤ b`, `2b ≤ c`, `c ≤ 2m`, at `a = b = m`, `c = 2m`.
`scale` has the coefficient `m` too: `m · a ≤ m · m`, `m · m ≤ m · a`, at `a = m`. Its products are twice as long as its numbers.

| Way | The equation |
| --- | --- |
| `plain` | step M50's `numberAt?` gives the result |
| `within` | `check` gives it, with a limit that is high enough |
| `stopped` | `check` with the limit 8 says `wide` at guard 1 |
| `log2` | step M66's `size` of `m` |
| `bits` | this step's `bits` of `m` |

`m = 2 ^ d - 1`, with `d` = 10, 100, 1,000, 10,000, 100,000, 1,000,000 and 10,000,000. `log2` up to 30,000 only. Each eleven times in one process, on an otherwise idle machine; the median counts. A run may take 60 s.

## Rule for the advice

The limit is cheap enough to be always on if `within` takes at most 10 ms more than `plain` up to 1,000 digits, and at most three times as long above.

## Changes after this was fixed

- In the first run `scale` at 10,000,000 digits passed the 60 s, because the kernel works out no power of 2 with an exponent above 2^24 in one step, and `bits` asked for one. `bits` now takes longer numbers in pieces, and everything was timed again.
