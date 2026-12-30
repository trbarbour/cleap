# Report M188A: `#logic_neg_find (changing := x)` for one requested value

30 December 2026 · decision: Tim's choice "Yes, adopt it" on the card that followed step M188 · base: main d87f6f04 · trace: `doc/trace/M188A.md`

**The command now says how a named input has to change so that the requested value is a result.** Before, it said that this is only known for any result. For boxes of 6 or of 10, a size of 8, and the value 3 (`Cleap/Bridge/M180Client.lean`):

```text
size, for the result 3: exactly 10 more is enough (18), by alternative 1 of 2
```

For any result the same size has 6 and 10 as its nearest numbers. So the value stands before the colon, in every such line.

## What changed

- `NegFind` uses `M188Seek.replyText` in place of `M180Seek.replyText`, which is removed. It is one match over all kinds of reply. For any result it calls step M171's search or step M180's, as before.
- The search, its limits, the kernel's check and the words are step M188's, as Tim saw them on the card. Requests without `(changing := …)` take the same path as before.
- `#logic_m188`, the private command of the study, is removed. Its tests now ask `#logic_neg_find`, with the same printed replies.
- **The guides**: the tutorial says what the line means for one value. The exercise `scripts/lu10/FIX.md` needed a second query to ask for one number and a change together. Now one request does it, and the exercise is shorter. It has the same two grants as before, 1250 and 650, and "exactly" is now proved for the desk itself.

## Evidence

- **The command itself, asked step M188's requests**: `scripts/m188a/check.py`, 1,109 requests, 1,811 lines about an input, all as recorded. That record was compared with trying every case without Lean. 686 lines have an exact number, in 913 no number helps, 4 are open, 208 need no change. With another requested number in the line, the script noticed all 1,603.
- **For any result**: `scripts/m180a/check.py`, 336 requests. 590 of 596 lines are as in step M180's record, and the 6 others are the change that step M182A has reported.
- **The guides**: `scripts/lu8/session.py run`, all 122 printed replies in 56 steps the same.
- **Four replies in the tests changed**, and they had to. They said that a change is only known for any result. Now they are, in `M167ATests`, `M171Tests`, `M179Tests` and `M180Tests`:

| Request | Line |
| --- | --- |
| `between` for 4, with `hi` = 3 | hi, for the result 4: exactly 1 more is enough (4) |
| `direct` 8 for 11 | needMon, for the result 11: exactly 1 less is enough (7) |
| `one` 7 for 9 | need, for the result 9: no number helps while the other inputs stay as they are |
| `boxes` 12 for 7 | size, for the result 7: no number helps while the other inputs stay as they are |

## Time

Nothing is timed again: the code is step M188's. There the line took 56 to 170 ms in the middle for most queries. **47 of 121 inputs took more than 100 ms**, and the slowest 736 ms (`nearer` 6 for 1, where a search stops). No time is lost where no input is named.

## What still isn't answered

More than eight alternatives, a `match` in an alternative, and unknowns that are bound inside the value of a name. The line says so.
