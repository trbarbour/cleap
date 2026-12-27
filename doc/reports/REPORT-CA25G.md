# Report: step CA25G (the pricing bound of CA24I)

26 December 2026 · Claude for Timothy Barbour · Brief: CA25G in `doc/TASK-AGDA-CA25.md` (PR 927) · Builds on [CA24I](REPORT-CA24I.md) · Trace [`doc/trace/CA25G.md`](../trace/CA25G.md) · Base `a5558f9c4fc1f028983c2952829f9404ea8a0f84` · Sources [`agda/clients/CA25G/`](../../agda/clients/CA25G), [`agda/test/refused/CA25G/`](../../agda/test/refused/CA25G), [`agda/ca25g/`](../../agda/ca25g)

## 1. Answer

**CA24I's bound is proved: on one line of sessions no block is priced twice.** A line is a schedule in which each request goes to the session that the one before has left. It holds for every plan, fuel, earlier decisions and finite schedule of pages and status questions.

**More is true.** The blocks priced so far are always the first ones of the plan, from the left and without a gap.

**A repeated question for the status prices nothing and leaves the session as it is,** also if pages came in between. After a cut, blocks without a price remain. No later question for the status touches them, only a page does.

**Going on twice from an old session prices again.** Both lines start at the same block, so what the shorter one prices is priced twice. "Once" belongs to a line, not to a session as a value.

**The compiled program enters exactly the number of blocks that the proved account notes,** in all 216 cases that were counted on one line, whether the replies are read first or the last session.

## 2. The marked session

`Marked` is CA24I's session with a mark on each block that has no price yet. Every function has the shape of CA24I's and also returns the marks whose blocks it prices. `judged`, CA24I's test of a block, is entered in two places, and both note the mark.

- **A mark belongs to a place.** `open-marked` numbers the blocks of the plan from the left. Two equal blocks have two marks.
- **The session can't use them.** The type of the marks is a parameter, so nothing can compare two.
- **It is for proofs.** CA24I's session is unchanged, and is what runs.

A block is *noted* when it is tested. If its route is against an earlier decision, the test ends before the price is computed. So the notes are an upper bound for prices.

## 3. What is proved

| Statement | Where |
| --- | --- |
| Without the marks, each request gives CA24I's reply and CA24I's next session | `Once.answer-follows` |
| The same for a schedule, replies and last session | `Once.erased`, `Right.same-replies` |
| The marks noted, and then those still open, are the marks open before | `Once.parted` |
| The noted ones are 0, 1, 2 and so on, at most as many as there are blocks | `Right.priced-first` |
| **No block is noted twice** | `Right.priced-once` |
| **After a question for the status and any further requests, the next one notes nothing and changes nothing** | `Right.status-once` |
| Of two lines from one session, the marks of one are the beginning of the other's | `Right.forked` |

`parted` is the whole reason: pricing only takes blocks off the front of the list. The rest follows from it, and no price or solver occurs in the argument.

## 4. Cases

By `refl` in `Controls`, with the marks for each request written by hand.

| Case | Noted |
| --- | --- |
| Empty page, a page of one, status twice, all, status: two blocks | none; 0; 1; none; none; none |
| The same block at three places, without a draw | 0; 1; 2, one for each page |
| Cut at block 0: status twice, a page, status | 0; none; the others; none |
| Blocks without an answer | the page that passes them notes them, the next one doesn't |
| A block behind a decision that was made otherwise | noted, without a price |

| Faulty claim | Refuted by | Passes for |
| --- | --- | --- |
| Once, for any two uses of a session | `fork-not-once`, `old-session`; refused `TwoLines` | `one-line` |
| Equal blocks are priced once together | refused `SameBlock` | each place |
| A status prices all blocks | `status-all`: fuel 0 stops at the first | `status-paid`: enough fuel |

## 5. The compiled session

Entries of `judged`, counted by GHC. *One line* is the same number in four demands: replies first, last session first, replies alone, last session alone. *Two lines* serves the first request once and all others twice.

| Query | Schedule | Noted by the proved account | One line | Two lines |
| --- | --- | ---: | ---: | ---: |
| 60 blocks with one row each, and one more | the first answer | 1 | 1 | 1 |
| | the status | 61 | 61 | 61 |
| | a page of 20, then the status twice | 61 | 61 | **102** |
| | ten pages of 2, the status after each | 61 | 61 | **120** |
| | the first answer, then all | 61 | 61 | **121** |
| The same with fuel for 30 | the status | 31 | 31 | 31 |
| | a page of 20, then the status twice | 31 | 31 | **42** |
| | all answers and the status | 61 | 61 | 61 |
| 3 blocks and one more, no fuel | the status | 1 | 1 | 1 |
| | the status, then the first answer | 4 | 4 | **7** |
| One block without a draw | an empty page | 0 | 0 | 0 |
| | the status | 1 | 1 | 1 |

All six queries with nine schedules are in [`recorded.txt`](../../agda/ca25g/recorded.txt). The sums for a price (`need`) are entered as often, since no query there has a decided route.

- **The last session alone costs as much as with its replies.** Finding out where a page ends needs the prices, though nobody reads the answers.
- **Compiled code doesn't share the two lines.** The blocks without a price keep no result, so each line prices them itself.

## 6. How it was checked

- **151,680 compiled requests** agree with CA24I's account in Python: 160 queries, 158 schedules, six ways. That account knows the rows and the prices, and no session. It also gives the blocks noted for each request, and what the last session holds.
- **324 processes were counted,** one for each query, schedule and way (`-fhpc`). The runner demands the exact numbers.
- **Nothing was timed.** The brief asks for counts, and CA24I has the times.

## 7. Limits

- **The proof is about the marked session, and the count about the compiled one.** The link between them is that replies and sessions are equal, and that the numbers agree where they were counted. Agda's equality says nothing of work.
- **The counts are of this Agda and this GHC.**
- **CA19B's plans only,** as in CA24I.

## 8. Recommendation

**Say in the client's documentation that a session is used in one line.** A client that goes back to an old one gets the right replies and pays again for the blocks between. If that becomes common, ask for the status before the fork: then nothing is left to price for a status, and after an uncut one for pages either.

No decision of Tim's is needed for this step to land.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca25g/run.py check'`, under ten minutes. CI doesn't run it.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca25g/roots.txt)`: passed.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its eight parts run in CI, and not here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes or unresolved assumptions. Trusted besides: GHC, its counters, and the account in Python.
