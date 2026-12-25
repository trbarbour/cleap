# Report: step CA18C (a result of the lazy search that the caller can narrow)

25 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA18.md`](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-CA18.md), CA18C · Trace [`doc/trace/CA18C.md`](../trace/CA18C.md) · Base `e246aad` · Sources [`agda/clients/CA18C/`](../../agda/clients/CA18C), [`agda/test/refused/CA18C/`](../../agda/test/refused/CA18C)

## 1. Answer

**Yes. Each success of the lazy search becomes an answer with open unknowns that a caller can narrow, and nothing is lost, invented or mixed up.** A bit that the path read is defined by its value. A bit that it didn't read stays open, and can still be shown to the caller.

**Narrowing first and reading out once gives the same list as expanding every success and then filtering** (`whole`). The list has the tag of the success, the whole row and the visible result. It agrees in members, order and repetitions, for every program of the fragment, every fuel and every list of conditions. No permutation is needed, if the first bit becomes the oldest unknown.

**The tag must stay until the conditions are over.** Two successes can show exactly the same bits and still have different rows behind them. A caller that keeps only one of them loses rows as soon as it asks for more (`merged-too-early`).

All of it is in the verified core. Nothing was compiled or timed.

## 2. The parts

The common context is a restriction: all alternatives of a program share `n` bits, and a choice between two alternatives is itself one of them (CA15B's `either`). A leaf returns `k` visible bits, each a constant or one of the `n` bits, perhaps negated.

| Module | Content |
| --- | --- |
| `Spec` | The specification: CA15B's paths, each success expanded into its rows, then a filter. No store and no open answer |
| `Regions` | The translation and the account of a search. It lists no row |
| `Exact` | One region: membership and lists |
| `Whole` | The whole search |
| `Controls` | Closed cases and wrong ways |

**The translation is made before projection.** The answer of CA15D shows all `n` bits with the `k` visible ones on top. A caller's condition speaks only of the visible ones, and `UnseenBit` is refused. `project` gives the visible bits alone, and narrowing after it gives the same visible rows (`projected`).

**The account has four kinds of entries, each with its tag:** a success with its answer, a success that the conditions have refused (`contradicted`), a failure of the program (`failed`), and a stopped path (`stopped`) with the rest of its program and the conditions that it still owes. The tag is the partial assignment that the path has read, so it includes the label of each alternative taken.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **A row is in the translated answer exactly if it is in the region of the path**, and shows what the leaf shows there | `member` |
| **The same after any list of conditions** | `member-restricted` |
| A success is refused exactly if no row of its answer satisfies the conditions together | `refusal` |
| The store of a region lists CA15B's rows in CA15B's order | `region-listed` |
| **Narrow, then read out, equals expand, then filter**, with tags | `whole` |
| Narrowing keeps each tag, and two lists of conditions are one | `kept-tag`, `narrow-twice` |
| Two successes with the same tag are the same one, so the tag names the derivation | `one-owner` |
| **A stopped path can be narrowed now and get its fuel later.** The account is the one that has all the fuel at once | `resumed` |
| What is delivered is a result of the program under that row and satisfies the conditions | `sound` |
| With one unit of fuel for each bit, every such result is delivered | `complete` |
| A row is delivered under one tag only | `one-tag` |

`sound` and `complete` compare with CA15B's `run`, which knows no search. They have no condition on the program.

## 4. Three counts

One example has two alternatives that both show `x`, and a bit `y` that nobody reads (`three-counts`):

| | Derivations | Completions with tags | Visible results |
| --- | --- | --- | --- |
| Before the condition | 2 | 8 | 2 |
| After "the visible bit is `true`" | 2 | 4 | 1 |

Each count answers another question. Derivations are the entries that still have an answer. Completions are the rows that `whole` lists. Neither follows from the visible results.

## 5. Controls

| Case | Name |
| --- | --- |
| A hidden bit that stays open; the four rows after the condition written out | `rows-after` |
| Success, contradiction, failure and stop in one search, each under its tag | `four-kinds`, `then-kinds` |
| The stopped path goes on and pays what it owes | `going-on`, `owed-kept` |
| A bit read twice; a bit that is shown but wasn't read | `read-twice` |
| Two open visible bits, related by a condition | `related` |

| Wrong way | What goes wrong |
| --- | --- |
| **One success stands for another that shows the same bits** (`merged`) | With `x` and `not x`, both show `false` and `true`, and nothing is seen to be missing (`unseen-before`). After the condition only two of the four rows are left (`merged-too-early`) |
| One success stands for another that shows less | With `x` and the constant `true`, one derivation is left and not two (`lost-derivation`). The visible results are still right |
| A stopped path forgets its conditions (`forgetful`) | It delivers a row that they exclude (`owed-forgotten`) |
| Unread bits are set to `false` before the caller speaks (`hasty`) | The answer is lost (`chosen-too-early`) |
| The first bit becomes the newest unknown | The same rows in another order (`other-order`) |

Seven refused files, each with an accepted twin: `MergedTags`, `ForgottenCondition`, `StoppedAsFailed`, `FalseForUnread`, `CompletionsAsDerivations`, `FirstBitNewest`, `UnseenBit`.

**When merging is harmless.** A client that only asks which visible results are possible, and never needs a row, a count or a source, loses nothing in these examples. That is an observation, not a theorem here.

## 6. Limits

- **A common context.** An alternative with private unknowns of its own needs them added to the `n` bits. CA15D's `andThen` could add them later, but that isn't combined here.
- **A leaf shows bits of the context**, not functions of several bits. The fragment of conditions is CA13H's: values, equality and disequality.
- **Conditions don't steer the search.** They come after it. A condition known earlier could prune a stopped path, which is CA15E's subject.
- **Fuel and order are CA15B's**, depth first at a fixed limit. The link to `Kics.Runtime.search` is CA15B's `searched`, for the successes before any condition. It wasn't composed with these theorems.
- Cost isn't studied. `whole` says what is listed, not how fast.

**For the shared code:** nothing is proposed, as the brief asks. If a client needs it, the parts to take over are `region`, `narrow` and the four kinds of entries.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=e246aad5c507151036597e348246ab60e8d795b5 agda/scripts/check.sh` | Passed, all eight parts, in 33 minutes. The seven refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca18c/roots.txt)` | Passed. The five modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3, for all cases. **Tested:** the closed cases of sections 4 and 5, by reduction inside Agda. **Measured:** nothing.
