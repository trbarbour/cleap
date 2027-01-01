# Report M217: eight costly replies

1 January 2027 · brief: `doc/TASK-LEAN-AFTER-1635.md`, M217 (PR 1702) · base: main at `b89a8f2a8` · trace: `doc/trace/M217.md`

**Most of the added time is a question whose answer changes nothing. Without it the seven plain requests take 125 to 200 ms less, and every reply stays the same, letter for letter.** The same change shortens the lines about a change of an input: 498 ms in the middle, 584 before. The computer was about twice as slow as on the day of step M211, so only times within one table can be compared.

No command changes in this step. Whether `#logic_neg_find` gets it is a question for Tim (section 6).

## 1. Where the time went

Step M211 found 125 requests that became more than 100 ms slower. 117 of them have a better line. Eight say the same as before: seven plain requests of step M190's queries, and `outside value 1 1`, a line about a change.

For the seven, one step at a time (first look, best of five, ms):

| Part | Time |
| --- | ---: |
| Reading the query, with the alternatives written out | about 1 |
| A proof about one alternative, second reading | 60 to 150 |
| The same proof with step M202A's reading | 32 to 58 |
| The proof that none of two or three alternatives has a result | 172 to 189 |
| The same with step M202A's reading | 91 to 102 |

So it is neither the search nor the reading. It is the kernel, which works out the moved query in every proof. `M202Front.front` asks of **every** name whether the query needs it, and goes through the whole alternative for that. The answer matters only if something in the value of the name can be moved. For a plain unknown, `let a := free`, nothing can. Step M202A asked about the query as a whole, where the question ends at the first choice. Step M211A asks for each alternative, and there it goes all the way.

Writing the alternatives out twice costs the kernel too, but only about 15 ms of 180.

## 2. The same query, sooner

`M217Quick.quick` looks at the value of the name first, and asks whether it is needed only if there is something to move. **`quick_eq`: it gives the same query as `front`.** So `each_eq` gives the same second reading, and every theorem of step M211 holds of it. The reply is about the query as it was written, as before.

## 3. A test for a second reading that can't help

`could` asks whether an alternative can be read after the move: its guards speak of names that can be read, and its result is a sum of them. **`read_could`: if the second reading reads an alternative, `could` has said yes.** So where it says no, the attempt can be left out and nothing is lost. **No useful attempt was skipped**, in the theorem and in all requests below.

Evaluated by Lean's `whnf`, the test cost 35 ms and saved 48. So the trial uses a compiled program for it, `waysRead`, which isn't proved. On all 53 queries it says what `could` says.

It helps only where no unread alternative can be read: 218 ms to 192 for `outside value 1 1`. Elsewhere it changes nothing that can be measured.

## 4. Times

The eight, medians of eight rounds, ms:

| Request | The command | Once more | `quick` | With the test | No second reading |
| --- | ---: | ---: | ---: | ---: | ---: |
| `two_HMA 2`, for 51 | 1,113 | 1,099 | 914 | 892 | 762 |
| `easy_BHA 2`, for 51 | 434 | 433 | 254 | 257 | 861 |
| `two_AMH 2`, for 51 | 1,101 | 1,090 | 918 | 931 | 780 |
| `easy_BAH 25`, any | 406 | 408 | 235 | 238 | 688 |
| `easy_AHB 2`, for 51 | 419 | 419 | 246 | 250 | 834 |
| `hard_SH 8`, for 13 | 373 | 375 | 229 | 229 | 895 |
| `easy_HAB 2`, for 12 | 310 | 308 | 184 | 186 | 823 |
| `outside value 1`, for 1, a change | 218 | 214 | 207 | 192 | 150 |

**The second reading itself is worth its time.** Without it, five of the seven take twice as long or more, since the table has to answer. In the other two (`two_…`) an alternative has a `match`, and the table answers in any case: about 760 ms of the reply are its.

Step M211's sample of 176 requests and 27 about the new queries, medians of three rounds, ms (middle, ninth tenth, longest):

| Requests | | The command | `quick` | With the test |
| --- | ---: | ---: | ---: | ---: |
| A change | 132 | 584, 1,541, 1,666 | 498, 1,134, 1,523 | 494, 1,128, 1,313 |
| A change, new queries | 18 | 495, 849, 872 | 477, 883, 917 | 465, 841, 891 |
| Plain | 44 | 176, 408, 1,089 | 164, 321, 869 | 160, 360, 922 |
| Plain, new queries | 9 | 190, 452, 452 | 192, 443, 443 | 190, 434, 434 |

- **No request is more than 100 ms slower**, neither in the medians nor in the first round of `quick`. The longest loss in the medians is 68 ms, for `fresh idle_match 1 45`. Asking the command twice gives differences of up to 111 ms, so that is chance.
- With the test, one request was 109 ms slower in the first round (`unread alone 7`, any), and not in the medians.
- The largest gain is 529 ms, for `m190 two_HMA 7 20` with a change.

## 5. The replies

| Requests | Number | Another reply with `quick` | With the test |
| --- | ---: | ---: | ---: |
| Step M211's, and its numbers asked again | 1,572 | 0 | 0 |
| Nine new queries (`fresh`) | 340 | 0 | 0 |
| The numbers that their lines name, and the neighbours | 51 | 0 | 0 |
| Step M198A's lines | 2,089 | 0 | not asked |
| Plain requests of steps M170, M174 and M143A | 1,818 | 0 | not asked |

- Against the command's own text, and against the records: 35 of step M211's replies have the user's name where the record says `unknown 1`, as step M211A intended.
- **The 840 complete lines are all there**, with the 78 that name a number that is enough, the 81 open ones and the 132 that say nothing.
- In the first run of the plain requests, six that stop at Lean's limits had the same words but came as a message, where the command reports an error. The private command left the error out. Repaired, and all 1,818 asked again. A refusal, a stop and a "no" are as distinct as before.
- The new queries have names in names, a choice in a name that depends on another name, and values that can't be read. Their truth was worked out with a loop for each name. None of the 304 lines and 87 plain replies is wrong. 82 lines say nothing and 59 leave something open, and so do 16 plain replies.

## 6. A question for Tim

**Should `#logic_neg_find` get the faster second reading?** I recommend it. It is a change of one definition, proved to give the same query, and no reply changes.

I don't recommend the test. It is right, but it needs 60 more lines of program that aren't proved, for about 25 ms on queries that the command can't read anyway.

## 7. Limits

- The times are of one computer on one day. The gain in the kernel was seen on a faster one too, before this protocol (182 to 104 ms for `easy_BAH 25`).
- Where a `match` stays, each alternative has a proof of its own, and each proof writes the alternatives out again. One proof for all of them might save about 50 ms for each. That wasn't tried.
- `could` is exact on these 53 queries. The theorem says only that it never says no wrongly.
