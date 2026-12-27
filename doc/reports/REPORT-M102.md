# Report: step M102 (step M84's search in the real command)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-867.md`, M102 (PR 928) · measured on main a5558f9c with PR 913 and PR 946, Lean 4.36.0 · measurement: `scripts/m102` · trace: `doc/trace/M102.md`

**In `#logic_neg_show` step M84's search saves nothing, so I advise against adopting it.** The 216 client requests take 0.8% more time in all, and the 44 generated ones 0.5% less. All messages are the same.

- **The "4 s instead of 81" of step M84 is right for the compiled search only.** The command runs the search in Lean's kernel.
- **The kernel already reuses repeated work.** Asked alone, it takes as long for five passes over the same points as for one.
- **The change is ready as a patch** (`scripts/m102/once.patch`), with the proof that all answers are the same. It isn't in this pull request.

No rule, table, command or default is changed.

## 1. What was compared

| Part of step M84 | In the comparison |
| --- | --- |
| `refuteOnce` | the same function as step M67's shorter search (PR 946). It is in both builds. Step M82 measured it: 2% on the client requests |
| `searchFromOnce`, one pass for the search and its four trials | **the difference between the two builds.** All users of the search have it |
| `verdict`, two answers of a rule from one search | not built into the command. The rule is asked in two places, and the kernel keeps the first result |
| `rowsOnce`, a tree in words | asked of the kernel alone (section 3) |

The patch changes the definition of `searchLast` and proves that it is the old one for all budgets and systems (`searchLast_eq`, with `propext` only). The full build passes with it.

## 2. The command

The limits were fixed before the first run (`PROTOCOL.md`). Seconds, before and after. A request counts with its median.

| | Requests | Before | After | Change |
| --- | ---: | ---: | ---: | ---: |
| **Client, all** | 216 | 159.3 | 160.6 | **+0.8%** |
| … with a certificate | 96 | 43.5 | 44.0 | +1.2% |
| … a tree of cases | 8 | 4.9 | 5.0 | +1.9% |
| … has a result | 75 | 19.8 | 20.3 | +2.7% |
| … no answer | 33 | 91.0 | 91.1 | +0.1% |
| **Generated, all** | 44 | 393.0 | 391.1 | **-0.5%** |
| … the kernel's part | | 207.6 | 206.8 | -0.4% |

- **Small objects:** 1,120.7 and 1,120.2 million for the client requests, 0.05% fewer.
- **Single requests:** three client requests lost more than 100 ms, and five gained as much. The largest loss is 0.6 s of 25 s (`priced(2, 3)` for the value 3), the largest gain 0.3 s of 4 s. In the generated set eight lost and seven gained.
- **A small difference on everything:** the changed build is slower by about 7 ms at the median, also on requests that don't reach this search, with equally many objects. So I don't put it down to the search. I don't know its cause.
- **Both limits are missed:** no set gains 5%, and three client requests lose more than 100 ms.

## 3. Why nothing is saved

A reply without a certificate asks three questions about one system: is there a tree, does its absence mean anything, and what is the reason. `Reuse.lean` puts them to the kernel together. Milliseconds, the median of five:

| Request | The first question alone | All three, a pass for each trial | All three, one pass |
| --- | ---: | ---: | ---: |
| `nested(2, 1)`, which has a tree | 34 | 34 | 35 |
| `chase` | 830 | 797 | 757 |
| `nested(13, 12)` | 270 | 551 | 411 |
| `gap` | 493 | 1,541 | 1,533 |
| `round3H` | 729 | 2,246 | 2,332 |

- **In `chase` the second and third question and all repeated passes cost nothing**: the kernel met the same terms before.
- **What the other three pay for is the trials themselves.** They look at new points, and the one-pass search has them too.
- **The times vary.** An earlier run had 378 and 367 for `nested(13, 12)`, and 1,902 and 2,376 for `round3H`.
- **`rowsOnce`:** 59.3 ms for the tree of `nested(2, 1)`, and 59.3 ms without it.

This fits the kernel's habit of keeping the results of terms. I didn't trace its store.

## 4. What I suggest

- **P1. Don't adopt the one-pass search or `rowsOnce`.** Their only reason was speed. The definition in use is simpler, and each trial says for itself what it reads.
- **P2. Keep step M84's module for compiled use.** A program that runs the search compiled saves 19% for the search and more for the other questions (`REPORT-M84`, section 3).
- **P3. Time the command before a compiled gain is proposed for it.** Steps M67, M84 and this one all show the same gap.

## 5. Checks, trusted inputs, and what is open

**Commands:** `scripts/m102/run.sh DIR BEFORE AFTER`, about two hours. `lake lean scripts/m102/Reuse.lean`, two minutes. **Raw data:** the `.tsv` files, `reuse.txt` and `summary.txt` in `scripts/m102`.

**Machine:** a cloud container with 4 processors. Nothing else ran, except an editor and a few reads of files.

**Not measured:** requests of real users, and the command with `verdict` or `rowsOnce` built in.
