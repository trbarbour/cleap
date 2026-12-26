# Report: step CA24O (open a stored search with one credit for all replays)

26 December 2026 · Claude for Timothy Barbour · Brief CA24O in `doc/TASK-AGDA-CA24.md` (#866) · Trace [`doc/trace/CA24O.md`](../trace/CA24O.md) · Base `e5a65d6fdb94fdc2b5b380f070eb8e5ffd04c4e7` · Sources [`agda/clients/CA24O/`](../../agda/clients/CA24O), [`agda/test/refused/CA24O/`](../../agda/test/refused/CA24O), [`agda/ca24o/`](../../agda/ca24o)

## 1. Answer

**The stored format works with one credit for all replays, without a change to the text.** The caller opens a text with Saved's own `open-text` and says how many transitions all replays together may cost. A move to the other store doesn't renew that.

**With enough credit nothing changes.** If the credit covers what Saved's client would replay for the same events, both show the same, step for step, and store the same texts. Without a move the number in the text is enough.

**With too little, no page is shown, and the client is told so.** `out-of-credit` is no verdict on the text or on its number.

**A wrong number costs no more than the credit.** Saved's client refuses a number past the end only when one replay comes to the end of the search. With moves in between that can take any amount of work. For the search of nine steps and two moves it takes 25 transitions. With a credit of 12 it takes 12.

## 2. What the caller sees

| What happens | Shown | When |
| --- | --- | --- |
| The text is refused | `refused` with Saved's reason | Before any search, whatever the credit |
| The number isn't reached yet | `suspended` with what is missing | There is credit left |
| No credit is left | `out-of-credit` with what is missing | The number may be right or wrong |
| The search ends before the number | `no-such-number` | A replay came to the end |

The credit is the caller's. It isn't in the text, and each opening gets a new one.

## 3. What is proved

For every client of `Saved.Opening`, query, text, store, credit, list of events, limit on the length, and policy for the first limit.

| Statement | Name in `CA24O.Right` |
| --- | --- |
| A text is refused with Saved's reason | `text-first` |
| An opened text is the text of one place, and the search begins there with the whole credit | `opened-funded` |
| All charges, over all moves, and the credit left are the credit given | `accounts`, `never-more` |
| The credit covers what Saved's client replays for these events (`needs`): the same is shown, the same text can be stored afterwards, and that amount is charged | `agrees` |
| Without a move, what is needed is at most the number | `one-replay`, `enough` |
| The text of a real search, opened by either policy with enough credit, shows what that search would have shown without the stop | `goes-on` |
| A number past the end shows no page, with any credit | `no-pages` |
| A number that the search has is never refused | `never-refused` |

`needs` counts transitions that Saved's client really makes. It isn't the sum of the allowances. So a huge allowance needs no huge credit.

## 4. The example of nine steps

`deep` has nine transitions with the first limit 1. The text is well formed, with a right check number, and has the number 10. Agda computes this for both policies and all four pairs of stores (`CA24O.Controls.nine`, `twelve`).

| Event | Credit 25 | Charge | Credit 12 | Charge |
| --- | --- | ---: | --- | ---: |
| `work 8` | suspended, 2 missing | 8 | suspended, 2 missing | 8 |
| move | suspended, 10 | 0 | suspended, 10 | 0 |
| `work 8` | suspended, 2 | 8 | out of credit, 6 | 4 |
| move | suspended, 10 | 0 | out of credit, 10 | 0 |
| `work 8` | suspended, 2 | 8 | out of credit, 10 | 0 |
| `work 1` | no such number | 1 | | |

The text with the number 9, which is right, ends with the credit of 12 in the same way. Only without the moves it is reached.

**The policy for the first limit** matters before the search and not after it. `exactly 2` refuses a text with the first limit 1 at once, for any credit (`by-the-text`).

## 5. Checks that must fail

- `CreditIsText`: no credit left, taken for a refusal of the text.
- `PendingIsRefused`: a check that isn't finished, taken for a refusal of the number.
- `MoveIsFree`: a move that is thought to give the credit back.

Each has an accepted twin in the same file.

## 6. The compiled client

`run.py check` uses the coin queries of Saved. No proof is compiled in.

- **Texts.** 2,400 runs print what is expected, with numbers in range and past the end, both policies, all pairs of stores and four credits. What is expected follows from the transitions that Saved's client reports one at a time, and from three numbers.
- **Agreement.** In 1,699 of these the credit covered all replays. Saved's client printed the same for them.
- **Refusals.** 935 damaged or foreign texts are refused with Saved's reason, for each of three credits. All eight reasons occur.

**Transitions as GHC counts them.** The same for both policies and all pairs of stores.

| What is done | Credit | Charged | New, for pages | Counted by GHC |
| --- | ---: | ---: | ---: | ---: |
| Nine steps, number 10, the example above | 25 | 25 | 0 | 25 |
| The same | 12 | 12 | 0 | 12 |
| The same, credit given back at a move | 12 | 25 | 0 | 25 |
| 126 steps, number 125: six replays, each abandoned, and one | 1,260 | 863 | 1 | 864 |
| The same | 252 | 252 | 0 | 252 |
| The same, credit given back at a move | 252 | 863 | 1 | 864 |
| A text refused for its first limit | 99 | 0 | 0 | 0 |

**Time.** The first 20 payments of 120 with at most 120 ones and 60 twos were read, and the number is 82,467. One transition is asked for at the end. GHC with its usual optimisation, the list store, seven interleaved rounds after a warm-up, nothing else running.

| What is done | Client | Median ms (range) | Allocated MB | Ends with |
| --- | --- | ---: | ---: | --- |
| One replay | Saved, no credit | 450 (391 to 572) | 805 | page |
| One replay | Credit: the number | 488 (405 to 533) | 805 | page |
| Five replays abandoned, and one | Saved, no credit | 2,871 (2,367 to 3,355) | 4,831 | page |
| The same | Credit: 6 times the number | 2,734 (2,359 to 3,282) | 4,831 | page |
| The same | Credit: twice the number | 855 (807 to 1,098) | 1,610 | out of credit |
| The same | Credit: the number | 427 (395 to 668) | 805 | out of credit |

The ranges overlap, and the allocation is the same: the credit itself costs nothing that I can measure. The time follows the transitions charged. Live data wasn't measured. All samples are in [`agda/ca24o/recorded/`](../../agda/ca24o/recorded).

## 7. Limits

- **A new opening has a new credit.** A caller who opens the same bad text again and again pays each time. A service needs a limit across openings too.
- **A ready client can lose its place** by a move that the credit doesn't cover, as in CA23D. The caller should compare the two numbers first.
- A credit below both the number and the search never decides (`CA23D.Within.undecided`). The caller sees the number when the text is opened, and can compare at once.
- The format still can't tell if a place in range is the client's own. The credit changes nothing there.
- Transitions, not time or memory. Finite trees and steps of one.
- The proofs are about the Agda functions. That the compiled client does just this work is a test.

## 8. Recommendation

1. Open a text from outside with a credit. The number in the text is enough for one replay, so a caller can refuse to go on if that is more than it wants to pay.
2. Keep the four verdicts apart in what a user reads.
3. If Tim wants this for all users of the format, the change is small: `open-text` with one more argument, beside the present one. The text stays as it is, so stored searches stay valid. I don't propose it as a default now.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca24o/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base e5a65d6fdb94fdc2b5b380f070eb8e5ffd04c4e7`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca24o/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=e5a65d6fdb94fdc2b5b380f070eb8e5ffd04c4e7 agda/scripts/check.sh`

The last runs all eight parts, and CI runs the same parts on every head of the pull request.
