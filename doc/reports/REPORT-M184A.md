# Report M184A: `#logic_neg_show (explaining)` says how much is excluded

30 December 2026 · decision: Tim's choice "Yes, on request" on the card that followed step M184 · base: main 909fd7e1 · trace: `doc/trace/M184A.md`

**`#logic_neg_show (explaining)` now says, below its usual answer, how much the table's evidence excludes**: only the requested number, every number on one side of it, or everything. For `part` 5 1 1, five hours needed and caps of 1 and 1:

```text
how much is excluded: there is no result at all
by guards 1, 2 and 3 alone:
  guard 1: 5 ≤ a + b
  guard 2: a ≤ 1
  guard 3: b ≤ 1
in 3 cases:
  if b ≤ 3 and a ≤ 1: no result, by guard 1
  if b ≤ 3 and a ≥ 2: no result, by guard 2
  if b ≥ 4: no result, by guard 3
checked by the kernel on the query itself
```

Without the word every reply is what it was, byte for byte.

## What changed

- `Cleap.Bridge.NegExplaining` declares the second form, and `Cleap.Bridge.NegTableGen` imports it. Nothing else changes there: the first form's syntax and elaborator aren't edited.
- `Cleap.Bridge.M184Explain` gives the second form its meaning. The words, the limits and the kernel's check are step M184's, as Tim saw them on the card. `Cleap.Bridge.NegFind` imports it.
- `Cleap.Bridge.M177Convert` is the part of `M177Client` that reads a table's evidence, moved as it was. So a user doesn't import that file's test queries and its command `#logic_m177`.
- `#m184_show`, the private command of the study, is removed. Its tests now ask the public command, with the same printed replies.
- The registration check (`Audit/Registration.lean`) also lists `M184Explain`, so it demands a fixture for the new command.
- The tutorial has a section about it, and Getting started a line.

## Why there are two forms

The explanation is built on the finders' reader, and that is built on the file of the table commands. So this file can't call it.

| Possible solution | For | Against |
| --- | --- | --- |
| Move the reader below the table commands | one elaborator | much code moves, and the command without the word changes |
| Declare the form only in `M184Explain` | the smallest change | a file that imports only a table would get "unknown identifier `explaining`" |
| **Declare it beside the command, explain it in `M184Explain`** | the command without the word isn't touched, and a missing import is named | two elaborators for one form |

The third is chosen. A file without the import gets: "the explanation isn't imported here; add `import Cleap.Bridge.NegFind` to the imports of this file".

`(explaining) x` could also be read as a term, the application of something called `explaining`. The new form comes first there. A request for such a term is written without the brackets, and `(explaining)` alone is still a term (`M184ATests`).

## Evidence

- **The command itself, asked all 2,145 requests of step M184**: `scripts/m184a/check.py`. Each reply is the one without the word and then the recorded explanation, letter by letter. 282 have an explanation, which step M184 compared with trying every case without Lean. The others have the recorded reason why there is none.
- **Without the word**: the same 2,145 requests asked of a build from before this step (`check.py DIR BASE`). No reply is different.
- **It leaves nothing behind**: no declaration, and nothing after a failure (`E5Fixtures/Explaining`).
- **The guides**: `scripts/lu8/session.py run`, 46 steps with 102 printed replies, all as printed. The two new ones are the tutorial's.

The whole comparison takes about 20 minutes on four cores. Nothing is timed again: the explanation is the code that step M184 timed, 43 ms in the middle and 68 ms at most, beside a reply of 115 ms.

## What still isn't explained

Evidence from a cycle among the guards, from the numbers that give one value, or for the alternatives of a choice, and a result that is a sum. The line gives the reason. `#logic_neg_find` has no such word, since its search isn't the table's evidence.
