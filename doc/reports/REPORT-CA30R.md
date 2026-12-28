# Report: step CA30R (both limits for a union, with a fixed number of solves)

27 December 2026 · Claude for Timothy Barbour · Brief: CA30R in `doc/TASK-AGDA-CA30.md` · Builds on [CA30D](REPORT-CA30D.md) and [CA30E](REPORT-CA30E.md) · Trace [`doc/trace/CA30R.md`](../trace/CA30R.md) · Base `d93c6bfb5d2c939839168a3c88a18a8cc1e33ed6` (with CA30D and CA30E) · Sources [`agda/clients/CA30R/`](../../agda/clients/CA30R), [`agda/test/refused/CA30R/`](../../agda/test/refused/CA30R), [`agda/ca30r/`](../../agda/ca30r)

## 1. Answer

**A client says how many pairs and triples may be solved, and gets a lower and an upper limit for the union. The number is always between them.** That is proved for every allowance, also for none. It holds whatever was solved, in whatever order (`union-around`, `union-around-any`).

**When the limits meet, the number is known and solving stops.** 40 blocks with the same image need 39 of 780 pairs. All families below reach their number or the best forest's limit with fewer solves than CA30E and CA30D one after the other.

| 40 blocks | The number | Allowed | Solved | Limits | ms |
| --- | --- | --- | --- | --- | --- |
| Same image | 256 | 0 | 0 | 256 to 10,240 | 3.1 |
| | | 39 or more | 39 | 256 to 256 | 6.3 |
| The last holds the others | 2⁴⁴ | 0 | 0 | 2⁴⁴ to 2⁴⁴ + 624 | 8.3 |
| | | 39 or more | 39 | 2⁴⁴ to 2⁴⁴ | 15.1 |
| In a path | 656 | 0 | 0 | 32 to 1,280 | 8.7 |
| | | 156 | 156 | 112 to 1,200 | 38 |
| | | 780 or more | 780 | 656 to 656 | 133 |

**The path shows where a small allowance helps little.** All blocks have the same number of tuples there, so nothing tells which 39 pairs share some.

## 2. How it works

**A ledger has a low and a high number for each pair.** Before the pair is solved, these are 0 and the smaller number of the two blocks. Afterwards both are the pair's number. The single blocks are always numbered first, and aren't part of the allowance.

- **The upper limit** takes the low numbers on CA30E's best forest off the sum of the blocks. An unsolved pair takes nothing off.
- **The lower limit** adds the blocks in the plan's order. Each brings its own number, less the high numbers of its pairs with the earlier blocks, plus what is certain of the triples on the forest. If that is negative, it brings nothing. The result is never below the largest block.

**Much of a triple is known without solving it.** Two pairs with y in both lie inside y. If their numbers add up to more than y has, the rest is in all three (`squeeze`). For equal images this gives the whole triple. In the 5,197 families of section 5 a triple had to be solved in only 20.

**Three rounds.** First the largest block with each other one, then the other pairs with the highest numbers first, then the triples. A question that can't tell anything new costs nothing. After each round the limits are compared.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The first ledger is right, and stays right with every pair and triple** | `fresh-right`, `solved-right` |
| **A right ledger gives limits around the number, with every plan** | `enclosed` |
| So after any questions at all, in any order | `after-any`, `union-around-any` |
| **For the program, with every allowance** | `run-good`, `union-around` |
| If the limits meet, they are the number | `limits-meet`, `union-known` |
| What is said of a triple is certain | `certain-right`, `squeeze` |
| A round solves and pays for the same questions, and no more than were left | `spend-is`, `paid` |

They hold for any members that each show finitely many things, and for CA27F's blocks. **The proofs don't depend on the choice of questions.** So another order can be tried without a new proof.

## 4. Controls

All of these hold by `refl`. The first limits in each row are those before any pair is solved.

| Blocks | The number | Limits with 0, 1, 2, … solves | Name |
| --- | --- | --- | --- |
| {0}, {1}, {0, 1} | 2 | 2–4, 2–3, 2–2 | `hub` |
| 2 tuples, none, 2 tuples | 3 | 2–4, 3–3 | `one-empty` |
| Each two share one tuple, all three don't | 3 | 2–6, 3–5, 3–4, 3–4 | `triangle` |
| Of three bits, each says that one is 1 | 7 | 4–12 with 0, 6–8 with 2 and 3, 7–8 with 4 | `bits` |

Agda also checks all 2,197 triples of CA28P's thirteen blocks, each with 0 to 4 solves (`all-small`).

**Wrong on purpose:**

| Wrong | What happens | Name |
| --- | --- | --- |
| An unsolved pair counts as empty for the lower limit | Limits 4 to 4, and the number is 2 | `empty-fails`, refused `UnsolvedIsEmpty` |
| An unsolved pair counts with its estimate for the upper limit | Limits 2 to 2, and the number is 3 | `shared-fails` |
| A triple is guessed from its pairs | The lower limit is 4, and the number is 3 | `guess-fails`, refused `GuessedTriple` |

Each has a right neighbour next to it.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca30r/run.py) lists the rows of each block. **5,197 families of up to six blocks agree, each with every allowance** from none to all pairs and triples, 44,010 in all:

| Families | Number |
| --- | --- |
| The limits meet before anything is solved | 1,424 |
| They meet with enough solves | 5,186 |
| They meet, and pairs are left unsolved | 4,069 |
| The lower limit is above CA30D's with the same forest | 3 |
| The lower limit isn't the number, with enough solves | 0 |
| **One solve more makes the lower limit smaller, at some point** | 64 |
| One solve more makes the upper limit larger | 0 |

These families are small and random, so the shares say nothing about real queries. If the limits don't meet, the upper one is that of the best forest. It was never above CA30E's limit, and the lower one never below CA30D's.

## 6. Counted and measured

"One after the other" is CA30E's limit with all pairs, and then CA30D's with the same forest. Solves are counted by GHC. Median of seven rounds in ms for the whole process.

| Blocks | Solves: one after the other | Solves: here | ms: one after the other | ms: here |
| --- | --- | --- | --- | --- |
| 20 in a path | 551 | 190 | 49.9 | 13.1 |
| 40 in a path | 2,301 | 780 | 618 | 134 |
| 40, the last holds the others | 1,560 | 39 | 386 | 15.2 |
| 40 with the same image | 1,560 | 39 | 54.0 | 6.3 |

The limits are the same in these. **The second limit is nearly free.** With the same allowance, CA30E's upper limit alone takes 133, 13.0 and 4.3 ms for the three families of 40.

**Where neither way reaches the number:** ten blocks that each say that one of ten bits is 1. The number is 1,023.

| Way | Solved | Limits | ms |
| --- | --- | --- | --- |
| Here, 0 allowed | 0 | 512 to 5,120 | 0.72 |
| Here, 9 allowed | 9 | 768 to 2,816 | 1.08 |
| Here, enough allowed | 81 | 896 to 2,816 | 3.78 |
| One after the other | 126 | 0 to 2,816 | 4.00 |

CA30D's sum takes off too much here. Adding the blocks one by one and never going down avoids that.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.44 ms, live data are at most 1.64 MB. Limits of 60 s and 2 GB weren't reached. Every output was compared, and checked against a number worked out by hand. Ranges are in [`times.txt`](../../agda/ca30r/times.txt), counts in [`recorded.txt`](../../agda/ca30r/recorded.txt), samples in [`raw.csv`](../../agda/ca30r/raw.csv).

## 7. Limits

- **One solve more can make the lower limit smaller,** because the plan changes. Both limits stay safe. Within one run the best limits so far are kept.
- **The order of questions is a choice, not proved to be good.** For blocks of equal size it is close to blind.
- **The limits are compared between the rounds only,** so up to one round can be solved after they would have met.
- **Not proved:** that the limits are the best possible for what is known.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca30r/run.py check'`, and `measure 7 agda/ca30r/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca30r/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca30r/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use `Blocks.bounded` where a client wants a number for a union of many blocks.** It has both limits for the solves of one, and says by itself when the number is known.
2. **Allow at least one solve for each block after the first.** That pays for the whole first round.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
