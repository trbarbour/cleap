# Report: step CA27H (what forked sessions price twice)

27 December 2026 · Claude for Timothy Barbour · Brief: CA27H in `doc/TASK-AGDA-CA27.md` (PR 1016) · Builds on [CA25G](REPORT-CA25G.md) and [CA24I](REPORT-CA24I.md) · Trace [`doc/trace/CA27H.md`](../trace/CA27H.md) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Sources [`agda/clients/CA27H/`](../../agda/clients/CA27H), [`agda/test/refused/CA27H/`](../../agda/test/refused/CA27H), [`agda/ca27h/`](../../agda/ca27h)

## 1. Answer

**In a tree of sessions a block is priced at most once for each line of requests,** and only by the first request on that line that needs it. This holds for every plan, fuel, earlier decisions and finite tree (`Bound.block-by-lines`, `never-below`).

- **On a single line** the bound is one, and the account is CA25G's (`line-once`, `line-same`).
- **After a fork from a cold session there is no limit.** The same line k times costs exactly k times as much (`fan-exact`), and no number is enough for all trees (`Controls.no-limit`).
- **After a fork from a warm one no block is priced any more** (`warm-free`). Warming costs one price for each open block, and with it the whole tree costs that much and no more (`warm-first`).

| 61 blocks, enough fuel | Blocks priced |
| --- | ---: |
| 100 questions for the status, all to the first session | 6,100 |
| One question for the status, then 100 to the session behind it | 61 |

**Warm for prices isn't warm for everything.** The status prices the blocks and doesn't solve their conditions. Ten lines that each read all rows still solve 610 blocks after it, as they do without it.

## 2. The tree

A session is a value, so more than one request can go to it. `Forks.Forks` is the finite tree of requests. `charges` lists what each request prices, by CA25G's marks. Without the marks the replies are those of CA24I's own sessions (`Bound.replies-same`).

A *line* is a way from the first session to a request behind which nothing is asked. `ends` counts them.

**The bound for all blocks together** is the number of lines times the number of blocks without a price at the start (`by-lines`). It holds for a tree at any session, not only at a new one. So a fork late in a session is charged only for what is still open there.

**Why.** CA25G shows for one request that the blocks it prices, and then those still open, are the blocks open before. If a request prices a block, the block isn't open below it. Beside it, it still is.

## 3. What is proved

| Statement | Where |
| --- | --- |
| Blocks priced ≤ lines × open blocks, for any session | `by-lines` with `all-of` |
| Each block ≤ lines, for a new session | `block-by-lines` |
| Below the request that prices a block it is never priced again | `first-only`, `never-below` |
| On one line: the account of CA25G, each block once | `line-same`, `line-once` |
| k times the same requests cost k times as much | `fan-exact` |
| Nothing open: nothing is priced in the whole tree | `warm-free` |
| Warming and all that follows: the open blocks, once | `warm-first` |
| The replies are CA24I's | `replies-same` |

The bound counts a line also if it needs no block, so it can be too high (`Controls.quiet-line`).

## 4. Cold and warm

| Fork | Priced |
| --- | --- |
| The status or a page, twice from a new session | the blocks both need, twice |
| After the first answer | block 0 once, the rest on each line |
| After a status `exhausted` | nothing |
| After a status `cut` | pages still price the blocks behind the first unpaid one, on each line |

**`cut` doesn't mean warm** (`Controls.cold-status`; refused `CutIsWarm`). The question stops at the first block that isn't paid. With fuel for 30 of 61 blocks, ten lines of pages after it price 331 blocks and not 31.

A page that reads everything warms in every case. But it leaves nothing to read for the lines behind it.

## 5. The compiled sessions

Entries of `judged` and of the solver, `CA15A.Solve.store`, counted by GHC. The runner demands that both equal the account.

| Tree, for 60 blocks with a row and one more | Lines | The bound | Priced | Solved |
| --- | ---: | ---: | ---: | ---: |
| The status | 1 | 61 | 61 | 0 |
| 10 times; 100 times | 10; 100 | 610; 6,100 | 610; 6,100 | 0; 0 |
| The status, then 100 times | 100 | 6,100 | 61 | 0 |
| 10 times all rows | 10 | 610 | 610 | 610 |
| The status, then 10 times all rows | 10 | 610 | 61 | **610** |
| A page of 20, then 10 times a page of 20 | 10 | 610 | 220 | 220 |
| The same with the status before the fork | 10 | 610 | 61 | 220 |
| 10 pages of 2 on one line, the status beside each | 10 | 610 | 520 | 20 |

The same trees with fuel for 30 are in [`recorded.txt`](../../agda/ca27h/recorded.txt).

**The preparation of a block is its solved conditions.** It is repeated on each line that reads the block, warm or cold. The number of solved blocks is compared for these 20 trees, and isn't a theorem.

## 6. What sharing would need

Agda's equality says nothing of this, so all of it would have to be checked in compiled code.

1. **A place for the result.** The session has to hold each block together with its price, not yet computed. Today it holds the block alone, so each line computes the price in its own call.
2. **The same fuel and decisions.** They are arguments of each request now. A stored price is right only for the ones it was made with, so they would belong to the session.
3. **Evaluation once, on demand.** GHC does this for a field of a constructor that is left lazy. A strict field would price all blocks at the start, and a compiler that copies the expression into its uses would price again.
4. **Memory.** An old session would keep the results as long as anyone holds it.

Then a price would be paid once for the whole tree, and the same could be done for solved conditions. This is an argument and isn't tried.

## 7. How it was checked

- **50,240 compiled requests** agree with CA24I's account in Python: 160 queries and all 157 trees of up to three requests. The account knows the rows and the prices, and no session.
- In 14,832 of the 25,120 pairs of query and tree a block is priced more than once. In 16,812 the bound is reached.
- **20 processes were counted,** one for each case and tree (`-fhpc`).
- **Nothing was timed.** The brief asks for the number of prices, and CA24I has the times.

## 8. Limits

- The proof is about the marked sessions. The compiled ones have the same replies, and the same counts where they were counted.
- The counts are of this Agda and this GHC. CA19B's plans only.

## 9. Recommendation

**Before several clients go on from one session, ask it once for the status.** If the reply is `exhausted`, no line prices anything after that. If it is `cut`, or if the lines read the same rows, let one line read them and share the rows.

No decision of Tim's is needed for this step to land.

## 10. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca27h/run.py check'`, about two minutes. CI doesn't run it.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca27h/roots.txt)`: passed.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its parts run in CI, and not here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes or unresolved assumptions. Trusted besides: GHC, its counters, and the account in Python.
