# Report: step CA21D (checking an untrusted number with bounded work)

26 December 2026 · Claude for Timothy Barbour · Brief [CA21D](../TASK-AGDA-CA21.md#ca21d) · Trace [`doc/trace/CA21D.md`](../trace/CA21D.md) · Base `c48309a1e6ad5744a1ea54d5d133a3edde6903cf` · Sources [`agda/clients/CA21D/`](../../agda/clients/CA21D), [`agda/test/refused/CA21D/`](../../agda/test/refused/CA21D), [`agda/ca21d/`](../../agda/ca21d)

## 1. Answer

**A stored number can be checked in pieces, with a limit on the work of each call.** A call gets an allowance of transitions and says `success` with the answers and the session, `invalid`, or `pending` with a state to go on from. It makes at most its allowance.

**Interruptions cost no transition.** However the allowance is divided, the verdict, the answers, the session and the number of transitions are the same. All calls together make no more transitions than the number says, and no more than the whole search has. So an enormous number on a tiny search is refused after the search's own few transitions.

**Pending is never invalid.** `invalid` is said only once the search has ended before the number. Whatever is answered, at any time, is what CA20J's `resume` answers in one go.

## 2. What is proved

For every finite tree, first limit, number T and list of allowances. N is the length of the whole search. The checker never computes it.

| Statement | Name in `CA21D.Right` |
| --- | --- |
| A call of w and then one of w′ give what one call of w + w′ gives, from any pause | `split` |
| From the start only the sum of the allowances matters, for the verdict and everything in it | `divided` |
| With T or with N transitions allowed, the answer is that of `resume` | `finished` |
| With less than both it is pending, and holds the search after just these transitions | `unfinished` |
| Any answer given is that of `resume` | `never-wrong` |
| A call makes at most its allowance | `each-call` |
| All calls together make at most the sum of the allowances, at most T and at most N | `all-calls` |
| The transitions made depend on the sum of the allowances alone | `same-cost` |

A pause carries the tree, the first limit and the number in its type. So it can't be continued as a check of another number.

**How it is proved.** A second checker does the same with one transition at a time and takes one from the number each time. It is easy to split. The real one is equal to it.

## 3. Smallest separating example

`deep` has 9 transitions with the first limit 1, and the first answer comes with the third. The stored number is 3 and the allowance 2. The checker says `pending`, with 1 missing. A checker that says `invalid` when its allowance is spent rejects this number, which a real history has (`Controls.hurried`, `hurried-wrong`).

## 4. Three costs, kept apart

- **Transitions of the search.** Bounded by the allowance, as above.
- **Arithmetic on the number.** One comparison and one subtraction in each call, whatever the allowance. The walk counts a number that is no larger than the allowance. Taking one from the stored number at each transition would handle all its digits each time.
- **Reading.** `Reading.read` gets a limit on the digits and says `too-long` without making the number. It looks at most one character past the limit (`looks-no-further`). Below the limit its cost grows with the square of the digits, since each digit multiplies the number so far.

## 5. Controls

| Case asked for | Name | What it shows |
| --- | --- | --- |
| Zero allowance | `no-allowance` | Pending, with all still missing |
| T = 0 | `nothing-to-do` | A success before any call |
| T at exhaustion | `at-the-end` | 9 in one call, in two and in nine: both answers, and `exhausted` |
| Enormous overrun on a tiny tree | `past-the-end`, `still-open`, `its-cost` | 10^30 is refused after 9 transitions, and still pending after 8 |
| A number of a different history | `another-history` | 3 and 6 are both valid and show the same answer. The checker can't tell which one was meant |
| Pending taken for invalid | `hurried`, `hurried-wrong` | Refuted at 2 of 3 transitions |

**Three refused files, each with an accepted twin:** `PendingInvalid`, `OtherPause` (a pause at 5 continued as a check of 6) and `HurriedRight` (the wrong checker with the proof for the right one).

## 6. The compiled program

`run.py check` compares it with a model written in Python, CA20I's list of the transitions of a tree. 2,288 runs of five clients print the verdict, answers, status and number of calls that the model expects. No proof is compiled into it.

**Transitions, as GHC counts them** in a complete tree with 2,047 nodes, for the numbers N, N + 1 and 10^1000:

| Client | Allowance 1 | Allowance 50 | Allowance N |
| --- | ---: | ---: | ---: |
| Goes on from each pause | 2,047 | 2,047 | 2,047 |
| Begins again at each call | not run | 44,725 | 2,047 |

**Time and memory.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, on a machine with nothing else running. A complete tree with N = 32,781 transitions. All samples are in [`agda/ca21d/recorded/`](../../agda/ca21d/recorded).

| Number | Client | Calls, at most | Median ms (range) | Allocated MB |
| --- | --- | ---: | ---: | ---: |
| N + 1 | A copy of `resume` | 1 | 13.0 (12.4 to 16.4) | 13.2 |
| N + 1 | Goes on from each pause | 1 | 12.2 (11.3 to 13.1) | 14.2 |
| N + 1 | Goes on from each pause | 1,000 | 13.1 (12.2 to 13.8) | 14.6 |
| N + 1 | Begins again at each call | 10 | 51.4 (50.6 to 68.4) | 70.7 |
| N, 16,384 answers printed | Goes on from each pause | 1,000 | 39.8 (39.3 to 42.7) | 558.4 |
| N, 16,384 answers printed | Puts the answers in order at each pause | 1,000 | 75.3 (73.8 to 98.7) | 753.9 |
| 10,000 digits | Goes on, one call | 1 | 20.9 (20.7 to 21.3) | 38.3 |
| 10,000 digits | Takes one from the number each time | 1 | 38.1 (37.3 to 38.4) | 176.2 |
| 10,000 digits | Only reads the number | | 12.9 (12.6 to 13.1) | 24.1 |

So 1,000 interruptions make no measurable difference in time, and add 3% to what is allocated. Most of the extra time for a long number is spent on reading it. Live data stays near 3.7 MB for every client that goes on. The times include about 3 ms to start the program, and in the rows with answers most of the time goes into printing them.

## 7. Limits

- Finite trees, steps of one, and the runtime's list as store.
- The bounds are proved for the checker's own steps (`walk`). GHC's count agrees with them in the runs above, and that is a test and no proof.
- The compiled program is lazy. A call's last transition can be made when its result is first used.
- To refuse an overrun takes the whole search. A caller should have a limit of its own on all calls together.
- A valid number shows nothing about its origin. The query, the first limit and the version of the charging rule have to be stored beside it.
- The limit on the digits is a choice of the caller. The checker has no default.

## 8. Recommendation

1. Use this check for a number that comes from outside, with a limit on the digits, an allowance for each call and a limit on all calls.
2. Treat `pending` as a reason to go on or to give up, and never as a fault in the number.
3. Keep the pause as it is between calls, and put the answers in order only at the end.
4. Keep `resume` for numbers that the program itself has stored.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca21d/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base c48309a1e6ad5744a1ea54d5d133a3edde6903cf`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca21d/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=c48309a1e6ad5744a1ea54d5d133a3edde6903cf agda/scripts/check.sh`

The last runs all eight parts, and CI runs the same parts on every head of the pull request.
