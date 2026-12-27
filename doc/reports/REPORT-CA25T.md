# Report: step CA25T (a funded opening that declines what it can't pay)

26 December 2026 · Claude for Timothy Barbour · Brief CA25T in `doc/TASK-AGDA-CA25.md` (#927) · Trace [`doc/trace/CA25T.md`](../trace/CA25T.md) · Base `536194573db7f7808eca5092cff60a32b8a73e9d` · Sources [`agda/clients/CA25T/`](../../agda/clients/CA25T), [`agda/test/refused/CA25T/`](../../agda/test/refused/CA25T), [`agda/ca25t/`](../../agda/ca25t)

## 1. Answer

**The two parts fit together without a new idea.** A text is opened with a credit as in CA24O, and each move first passes CA24A's guard. A move that the credit can't pay for is declined, and the search stays where it is, with its page, its credit and its text to store.

**Deleting the declined moves gives back CA24O's history.** What is seen, what is charged, the credit left, and the text to store are the same as without a guard on the other events. This holds after every event, so for each text stored on the way.

**Judging a text isn't touched.** The opening is CA24O's own, and that is Saved's. So the reasons of refusals and the caller's policy for the first limit stay as they are.

**If the credit covers the number in the text, the client can't lose it.** Whatever events come, enough calls afterwards reach the number or refuse it. CA24O alone doesn't have this property: one move too many is the end.

## 2. The case that the brief asks for

The search has nine transitions, the text the number 3, and the credit is 5. That is enough for one replay, and not for the next move.

| Event | CA24O | Charge | With the guard | Charge |
| --- | --- | ---: | --- | ---: |
| Work | there | 3 | there | 3 |
| Move | suspended, 3 missing | 0 | declined: 3 needed, 2 left | 0 |
| Work | out of credit, 1 missing | 2 | there | 0 |
| Page | out of credit, 1 missing | 0 | the page, up to 8 | 0 |
| To store | nothing | | the text with the number 8 | |

`Controls.lost` and `one-replay` compute this, the second for both policies and all four pairs of stores.

## 3. What is proved

For every client of `Saved.Opening`, query, text, store, credit, policy and list of events.

| Statement | Name in `CA25T.Right` |
| --- | --- |
| On the events without the declined moves, CA24O shows and charges the same, has the same credit left, and stores the same text | `recovered` |
| All charges and the credit left are the credit given | `accounts`, `never-more` |
| If the credit covers what Saved's client replays for the accepted events, the same is shown and stored as by Saved | `agrees` |
| A text is refused with Saved's reason, whatever the credit | `judged-first` |
| The first limit stays that of the text | `first-kept` |
| A text stored at any time opens again, by the text's policy or by asking for its first limit, at the number of that time | `opens-again` |
| A declined move changes nothing that is seen later, nor the text to store | `no-change`, `still-stored` |
| If the credit covers the number, then after any events enough calls come to a verdict | `decides` |
| A number past the end gets no page, and one in range is never refused | `no-pages`, `never-refused` |

They follow from the theorems of CA23D, CA24A and CA24O, through one lemma for each thing that is seen. No induction over the search is repeated.

## 4. Checks that must fail

Each has an accepted twin in the same file.

- `SearchLost`: the client without the guard, offered with the text that the guarded one can still store.
- `StaleNumber`: a guard that compares with the number in the text. After a page that number is too small.
- `DeclinedIsRefused`: a declined move, taken for the verdict that the number is wrong.

## 5. The compiled client

`run.py check` uses the coin queries of Saved. No proof is compiled in.

- **Texts.** 7,466 runs print what a second model expects, with and without the guard, for both policies, all pairs of stores, and numbers in range and past the end.
- **Recovered.** 810 of the guarded runs declined a move. For each of them the client without a guard prints the same on the other events, but for the declined lines, and the same text at the end.
- **Stored again.** 288 chains of three openings, each from the text that the client itself had stored before, with a credit that covers the number. Each ended with a text to store.
- **Refusals.** 935 damaged or foreign texts are refused with Saved's reason, for each of three credits. All eight reasons occur.

**Transitions as GHC counts them.** The same for both policies and all pairs of stores. The first search has nine transitions, the others 126.

| What is done | Credit | Client | Charged | New, for pages | Counted by GHC | Ends with |
| --- | ---: | --- | ---: | ---: | ---: | --- |
| Number 10 of nine: eight, a move, eight | 12 | guarded | 9 | 0 | 9 | no such number |
| | | CA24O | 12 | 0 | 12 | out of credit |
| Number 40: a replay, a move, a page | 60 | guarded | 40 | 31 | 71 | page, number 71 |
| | | CA24O | 60 | 0 | 60 | out of credit |
| Number 40: a move that is just covered, a second one, a page | 80 | guarded | 80 | 31 | 111 | page, number 71 |
| | | CA24O | 80 | 0 | 80 | out of credit |
| Number 40: a move, another during its replay, a page | 100 | guarded | 80 | 31 | 111 | page, number 71 |
| | | CA24O | 100 | 0 | 100 | out of credit |
| Number 40: a page, a move, a page | 100 | guarded | 40 | 64 | 104 | page, number 104 |
| | | Compared with the text's number | 100 | 60 | 160 | out of credit |

**Time.** The number is 56,811, and one transition is asked for at the end. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else running, one process for each run, whose start takes 4 ms (3 to 5). "Most live" is from a separate run in which every collection sees all live data. This is for lists on both sides. The other three pairs are in [`agda/ca25t/recorded/`](../../agda/ca25t/recorded), with all samples.

| What is done | Credit | Client | Median ms (range) | Allocated MB | Most live MB | Charged | Ends with |
| --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| Opened, a page | the number | guarded | 332 (322 to 425) | 588 | 0.5 | 56,811 | page |
| | | CA24O | 311 (258 to 328) | 588 | 0.5 | 56,811 | page |
| A move and a page | twice | guarded | 607 (522 to 644) | 1,176 | 0.5 | 113,622 | page |
| | | CA24O | 615 (530 to 640) | 1,176 | 0.5 | 113,622 | page |
| A move and a page | one and a half | guarded | 322 (267 to 355) | 588 | 0.5 | 56,811 | page |
| | | CA24O | 390 (376 to 623) | 903 | 0.5 | 85,216 | nothing |
| 5,000 moves and a page | one and a half | guarded | 375 (355 to 391) | 916 | 0.9 | 56,811 | page |
| | | CA24O | 443 (400 to 487) | 1,166 | 1.0 | 85,216 | nothing |

Where nothing is declined, the allocation is the same with and without the guard, and the ranges of time overlap.

## 6. The proposed interface

This is a proposal on paper. Saved isn't changed, and nothing here is in use. It would be a new module beside `Saved.Opening`, say `Saved.Funded`:

| Name | Type, shortened | From |
| --- | --- | --- |
| `open-funded` | `(credit limit : Nat) → First → (q : Query) → Keeping → List Symbol → Opened q` | CA24O |
| `handle` | `Event → Funded q → Handled q` | CA25T |
| `text-of` | `Funded q → Maybe (List Symbol)` | CA24O |

- **It only adds.** `Saved.Opening.open-text`, its events and its verdicts stay. The text is the same, so what is stored today can be opened by either, and what either stores can be opened by the other.
- **A user gets one more answer**, `declined` with the number and the credit. It should read as "this move costs more than is left", and never as "this search is wrong".
- **The credit is the caller's.** It isn't stored, and has no default that I could justify. The number in the text is the least that makes sense.
- The one lasting cost is a second way to open a text, and so a second set of theorems to keep. Most of these are in place, in CA23D, CA24A, CA24O and here.

## 7. Limits

- **The guard is careful.** A move after which nothing is asked would cost nothing, and is declined all the same (`Controls.careful`).
- **It looks at one search.** A credit common to many openings is CA25I's subject. The two aren't combined here.
- A credit below the number in the text is accepted, and may never decide. A caller can compare the two when the text is opened.
- The timing was made just before CA24O landed, on the same sources. The checks were run again on the base.
- Transitions, not time or memory. Finite trees and steps of one.
- The proofs are about the Agda functions. That the compiled client does just this work is a test.

## 8. Recommendation

1. If saved searches are ever offered with a credit, offer them with this guard, and not CA24O alone. It costs nothing measurable, and without it one move too many loses the search.
2. Use `while-able`. The older rule leaves a gap during a replay (REPORT-CA24A).
3. Whether to offer it at all is Tim's decision, for later.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca25t/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 536194573db7f7808eca5092cff60a32b8a73e9d`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca25t/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=536194573db7f7808eca5092cff60a32b8a73e9d agda/scripts/check.sh`

The last runs all eight parts, and CI runs the same parts on every head of the pull request.
