# Report: step CA32J (a batch of demands in bounded pieces)

28 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA32.md` (PR 1315), CA32J · Trace [`doc/trace/CA32J.md`](../trace/CA32J.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32J/`](../../agda/clients/CA32J), [`agda/test/refused/CA32J/`](../../agda/test/refused/CA32J), [`agda/ca32j/`](../../agda/ca32j)

## 1. Answer

**A batch can be served in pieces, and the split doesn't show.** The code is compared once, before the first piece. For every code, ticket, list of units and length of a piece, all pieces together give CA31J's replies, with every verdict on the way and all units handed back, and its final ticket. This is proved.

**Another code is refused as in the batch, also without a demand.** That is why the comparison stands before the pieces and not in each of them: without a demand there is no piece.

**A caller can stop behind any piece.** It then has the replies and the ticket of a batch with just those demands. Units of later pieces were never granted. Going on from that ticket with the other demands completes the batch.

**Pieces save memory, and hardly any time.** For 4,096 grants of one unit the replies of a batch that is kept take 646 kB beside the 734 kB of the request. In pieces they add nothing that shows. The times are close, 13.1 ms against 14.8 in that case. A code check for each piece of 16 would cost 7 to 10 ms.

**Recommendation:** use pieces where a caller handles thousands of replies one after the other, or wants to stop between them. For the length take what suits the caller: 16 and 256 cost the same. A caller that wants all replies at once can stay with CA31J's batch.

## 2. How it works

| Module | Content |
| --- | --- |
| `Pieces` | The division, the pieces, a stop, and the desk. No proof |
| `Exact` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison prints. Not in the verified core |

**The division** (`in-pieces n`) gives pieces of n + 1 demands, and a shorter last one. So no length means "no progress".

**Each piece** (`Pieces`) has its replies and the saved reply behind it, whose type names the question. The next piece is made from that one. In the compiled program it is made when it is asked for.

**At the desk** (`serve`) the code comes first, by CA30J's comparison. A right one gives a `Stream`: the ticket and its pieces. `all-of` puts them together, and `stopped m` takes the first m.

**How one demand is met** is CA31J's `Step`. The theorems hold for any step, and the program uses CA31J's short one.

## 3. What is proved

For all questions, codes, tickets, lists of units, and lengths of a piece.

| Statement | Name |
| --- | --- |
| No demand is lost or moved by the division | `nothing-lost` |
| Each piece has at least one demand and at most n + 1 | `all-short` |
| **However the demands are divided, all pieces give CA31J's run** | `PIECES` |
| **The same at the desk, for a right code and a wrong one, with demands or without** | `pieces-are-batch` |
| Another code is refused | `refuses` |
| **After a stop: the replies and the ticket of a batch of the demands up to there** | `TAKEN`, `stopped-is-batch` |
| **Who goes on from there completes the batch** | `goes-on-as-batch` |
| After a stop at a decisive reply, later replies would only have handed their units back | `no-news` |

`goes-on-as-batch` compares the code a second time, since a stopped caller comes back with a ticket. That is the ticket's own code there.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| Seven demands in threes | Pieces of 3, 3 and 1. In tens: one piece. No demand: no piece | `divisions` |
| **Units 1, 0, 0, then 1, 4, 2, then 0** | Two replies without a unit keep their bounds. The verdict comes in the second piece, and 3 of its 4 units come back, then all later ones | `in-threes` |
| **Another code, with demands and without** | Refused both times. With the own code and no demand: no piece, and the ticket stays | `codes` |
| Stopped after the first piece, and gone on | The bounds of one unit, then the other four replies | `after-one` |
| Stopped before the first piece, or after more than there are | The ticket as it was, or everything | `none-and-all` |

| Wrong account | Refused file |
| --- | --- |
| The code compared at each piece only, for no demand | `CheckedByPiece` |
| A piece of one question on another one's ticket | `OtherQuestion` |
| The units of all demands on the ticket of a stop | `StoppedCredit` |

I also planted eight faults in copies of `Pieces` and `Exact`. Agda refused each of them.

## 5. Compiled

[`agda/ca32j/run.py`](../../agda/ca32j/run.py) compares with CA31J's account in Python, which counts rows and has no state.

**4,257 lists agree,** of up to 8 demands of 0 to 3 units, in pieces of 1 to 3. Each reply, the units left and the last reply are the account's in pieces, in one batch, with a code check for each piece, stopped, and stopped and gone on.

| Among them | Lists |
| --- | ---: |
| About one question, and about two | 696 and 3,561 |
| Another code without a demand: refused before the first piece, let through if each piece is checked | 420 |
| One question, with a piece that has no unit | 254 |
| One question, decided on the way | 479 |
| One question, stopped before the last demand | 386 |
| Of these, stopped behind a decisive reply | 317 |

On purpose wrong, going on from the ticket of the start after a stop: other replies in 398 lists.

**Work for 4,096 demands** on a full plan with 255 splits, whose code has 2,316 numbers, by GHC's own counting. 257 rows are wanted of 256:

| Way | Steps over two codes | Solver starts |
| --- | ---: | ---: |
| In pieces of 16 or 256, or one batch | 2,317 | 256 |
| Stopped half way and gone on | 4,634 | 256 |
| A code check for each piece of 256 | 37,072 | 256 |
| A code check for each piece of 16 | 593,152 | 256 |

The steps along the plan are the same in all these ways.

**The list is divided only as far as pieces are taken.** For the first piece of 16 the program enters the division (`fill`) 16 times, and for all pieces 4,096 times. My first version took each pair apart as soon as it had it, and so went through all 4,096 demands before the first piece. The review found that. No theorem tells the two apart, so `recorded.txt` now counts these steps.

**Times and memory.** The program adds up all replies (how many of each verdict, the bounds, the units left) and prints the last one. "Kept" works all replies out and holds them before it uses the first.

Milliseconds for one request of 4,096 demands in a new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 3.99 (3.42 to 4.65).

| Demands | Pieces of 256 | Pieces of 16 | Only the first piece of 16 | Stop half way and go on, 256 | Code check for each 256 | Code check for each 16 | One batch, used as it comes | One batch, kept |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 128 rows wanted, one unit in each sixteenth demand | 9.5 (9.2 to 10.1) | 9.7 (9.2 to 10.7) | 7.8 (7.2 to 8.6) | 9.9 (9.7 to 10.3) | 10.2 (9.6 to 11.2) | 16.7 (16.0 to 18.8) | 9.4 (8.6 to 10.5) | 9.8 (9.4 to 10.5) |
| 128 rows wanted, one unit in each | 9.5 (8.8 to 10.4) | 10.2 (9.3 to 10.8) | 7.7 (7.1 to 8.7) | 9.9 (9.5 to 11.0) | 10.2 (10.0 to 11.3) | 17.5 (16.7 to 18.0) | 10.2 (9.8 to 12.5) | 9.9 (9.5 to 11.0) |
| 257 wanted, one unit in each sixteenth demand | 12.0 (11.3 to 13.8) | 12.6 (11.6 to 13.5) | 7.8 (7.0 to 8.4) | 12.2 (11.5 to 18.9) | 14.1 (12.9 to 14.5) | 20.4 (18.7 to 22.0) | 13.1 (11.8 to 15.0) | 13.3 (12.2 to 14.6) |
| 257 wanted, one unit in each | 13.1 (12.3 to 14.3) | 12.0 (11.3 to 13.2) | 7.8 (7.1 to 10.0) | 13.4 (12.9 to 13.8) | 15.9 (14.8 to 19.2) | 22.1 (21.0 to 22.5) | 14.6 (14.2 to 15.1) | 14.8 (13.1 to 15.3) |
| 257 wanted, no unit | 8.2 (7.6 to 8.7) | 7.9 (7.6 to 8.6) | 7.6 (7.0 to 8.5) | 8.8 (8.1 to 9.3) | 8.8 (8.1 to 11.6) | 15.2 (14.9 to 16.4) | 8.0 (7.5 to 9.4) | 8.0 (7.8 to 9.4) |

Most live data that a collection saw, in a separate run with a nursery of 64 kB:

| Demands | Pieces of 256 | Code check for each 256 | One batch, used as it comes | One batch, kept |
| --- | ---: | ---: | ---: | ---: |
| 128 rows wanted, one unit in each sixteenth demand | 734 kB | 827 kB | 734 kB | 749 kB |
| 128 rows wanted, one unit in each | 734 kB | 1,002 kB | 995 kB | 906 kB |
| 257 wanted, one unit in each sixteenth demand | 734 kB | 962 kB | 841 kB | 998 kB |
| 257 wanted, one unit in each | 734 kB | 1,129 kB | 1,537 kB | 1,379 kB |
| 257 wanted, no unit | 734 kB | 827 kB | 734 kB | 734 kB |

**What this says:**

- **734 kB is the request itself,** its list of units and two copies of the code, as the case without a unit shows. In pieces the replies never come on top of it.
- **Kept replies cost up to 646 kB more,** about 158 bytes for each. That is the case where nearly all bounds differ or units come back.
- **A batch that is used as it comes isn't smaller than a kept one.** It allocates twice as much in the case with a unit in each and 257 rows wanted (37.8 MB against 18.7 in pieces). I didn't look for the cause. The last ticket stands beside the list there, and may hold on to it.
- **The times are close.** The medians of a kept batch are at most 2.8 ms above those of pieces, and mostly within the spread. Only a code check for each piece of 16 shows, with 7 to 10 ms more.
- **A caller that stops early pays for what it takes.** After the first piece of 16 the time no longer depends on the demands: it is that of the request itself.

Four processors, a load of 1.09 before the start. While the timing ran I only edited files on that machine. All cases are in `times.txt`, and all rounds in `raw.csv`.

## 6. Limits

- The list of units itself is there from the start. Demands that arrive one by one would need another interface.
- `other-pieces` divides the list again up to the stop. A caller that keeps the rest of its list doesn't need it.
- A stop is behind a piece, not inside one. Pieces of one demand give a stop anywhere.
- That the list is divided no further than needed, and that a used piece is let go, holds for a caller that keeps no reply. It comes from Haskell's laziness and is measured, not proved.
- As with CA30J, a ticket lives in one process, and one fixed function gives the questions of the codes.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=be9e3a710e05983cd126d2d6187236abf04083e6 agda/scripts/check.sh` | Passed, all 13 parts, in one tree with the files of CA32I and CA32G, which share nothing with these. That was before the review's change to three helper lines of `Pieces`. After it I ran the step's modules, refused files, faults, roots and comparison again, and left the whole check to CI |
| `agda/caf2/run.sh roots $(cat agda/ca32j/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca32j/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the steps. **Measured:** times and live data. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
