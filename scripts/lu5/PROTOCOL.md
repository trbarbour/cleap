# Step LU5: a first run from the guides, and a warning for a choice after guards, fixed before either was tried

Brief: `doc/TASK-LEAN-AFTER-1147.md`, LU5. Changes after this commit are listed at the end, with their reason.

## 1. The first run

**No new reader is available, so this is a scripted rehearsal.** I know the code, so the times and the obstacles are a lower bound. What a person would find hard isn't measured.

- A fresh clone of main at 087b1f36, with nothing built, in a directory of its own. Lean 4.36.0 is already on the machine.
- The commands are only those of `doc/GETTING-STARTED.md`, then of `doc/TUTORIAL.md` as far as the part that one's own query needs. Each is recorded with its exit code, time and output.
- Then a small desk of one's own: **Ada and Ben cover Monday and Tuesday.** Monday needs 5 hours and Tuesday 4. Ada can work at most 3 a day, Ben at most 4 on Monday and 2 on Tuesday. Ada works at most 5 hours in all.
  1. Is there a plan?
  2. Ben is away on Monday, which makes it impossible. Which constraints does the reply name?
  3. A question about one value: can Ada have 0 hours on Monday? And 1?
- I may use for it only what the two guides say. **Each time that isn't enough, I write down what I wrote, what came back and where I found the answer.**
- Every reply is checked by trying all plans, without Lean.
- **Time to the first result** is counted from the clone to the first message that answers a request, and to the first reply about one's own desk.

The tutorial's change is a patch, kept here as data. It counts as tested if its blocks run in the printed order in the fresh clone and give the printed replies.

## 2. The warning

`g &> x <|> y` means `(g &> x) <|> y`. The warning is private: only a file that imports it sees it. It reads the text of a definition and changes nothing.

**It speaks** at the `<|>` whose left side ends an unbracketed `… &> x`, once for each row of alternatives. It names the guards that hold on the left only, and shows both ways to write what is meant.
**It is silent** for `g &> (x <|> y)`, for `(g &> x) <|> y`, and for a choice without a guard before it.

Cases, with what must happen:

| Case | Expected |
| --- | --- |
| step LU3's `loose` | one warning, at its `<|>` |
| step LU3's `tight` | silent |
| `(g &> x) <|> y` | silent |
| `x <|> y`, `x <|> g &> y` | silent |
| `g &> x <|> y <|> z`, `g &> x <|> h &> y <|> z` | one warning, at the first `<|>` |
| `x <|> g &> y <|> z` | one warning, at the second `<|>` |
| a choice inside a guarded alternative, `g &> (h &> x <|> y)` | one warning, which names `h` and not `g` |
| the same after `let y := free;`, in `if`, `match` and an argument | as without them |
| comments between the guards, and before `<|>` | the same places, and no comment in the message |
| `<|>` in ordinary Lean code | silent |

- **Meaning unchanged:** each case is compiled with and without the import, and the lifted definitions are equal as terms.
- **Both repairs are right:** the definition with the first repair has the guards on both sides, and with the second it equals the original.
- **Noise:** every `@[logic]` definition of the repository is read. I count the warnings and judge each by its text and comment: a mistake, meant, or can't tell. There is no threshold: the number goes to Tim with the recommendation.

No preset, and no change to a command, a default, a generator or a live guide.

## Changes after the first commit

- The clone took main at 92c30a69, which had moved on by two merges (#1200 and #1203). Neither touches what the guides use.
- The slips of section 1 were chosen after the first desk had worked at once: ten things that the guides don't settle. They aren't a sample of what users do.
- The message's advice was changed once: the first repair alone left the alternatives' own guards unbracketed, and the warning then spoke a second time. It now shows both pairs of brackets.
