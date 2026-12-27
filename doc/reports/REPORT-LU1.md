# Report: step LU1 (a week's work for two people)

27 December 2026 · source: "The next test I would run" in `doc/LEAN-OUTLOOK.md` · base: main aa817e4e, Lean 4.36.0 · client: `Cleap/Bridge/LU1Client.lean` · tests: `LU1Tests.lean` · timings: `scripts/lu1/weeks.py` · trace: `doc/trace/LU1.md`

**The week can be asked about today, and every answer was right. With days of two hours all 26 variants are answered in 5 seconds or less. With days of eight hours 12 of the 26 get no answer, after 16 seconds each. The finder of step M30, which is in the repository and in no command, settles all of them in under 2 milliseconds and names the constraints that conflict.**

- **What works well.** The generated `week.graph_iff` is the problem as a person would write it, so a "no" from the command became the theorem that no plan exists. Changing a capacity is a change of one number.
- **What a "no" doesn't say.** Without Ben's Thursday, three constraints conflict, all on Thursday. The explanation begins with Monday, shows 12 of 46 nodes, and never says so.
- **What stands beside the problem.** Five things that aren't part of it, and a second question about the same week needs the whole week written out again.

These are my own trials. No user has reported anything here. No command, default or rule is changed.

## 1. The problem

Each day from Monday to Friday needs `need` hours of cover. Ada and Ben are each free for some hours a day, and each works at most so many hours a week. A plan says who works how many hours on which day. That is 13 numbers given, 10 to find and 17 constraints.

`Allowed` states this in ordinary Lean. `plans` lists every plan by trying them all, without CLeaP, and `mem_plans` proves the list complete.

| Asked | Reply | The list has | Time |
| --- | --- | --- | ---: |
| Is there a plan for `base`? | yes, with all ten numbers by name | 2 plans | 1.5 s |
| Is the second plan allowed? | yes | it's there | 1.0 s |
| Is a plan with 6 hours for Ada allowed, when she may work 5? | no | it isn't | 1.9 s |
| Is there a plan besides the first? | the second | 1 other | 2.1 s |
| Is there a plan without Ben's Tuesday? | no | none | 4.1 s |
| And if Ada may work 6 hours? | yes | 1 plan | 1.4 s |
| Is there a plan without Ben's Thursday? | no | none | 4.4 s |

`week_iff` proves, for every week, that the graph of `week` is `Allowed`. With it the last "no" becomes `¬ ∃ p, Allowed noThu p`.

## 2. What was refused, in the order I met it

| I wrote | What happened | What I did |
| --- | --- | --- |
| A plan as a `structure` with fields of type `N` | "has no lifted type (use `deriving instance Lifted …`)" | **The first unsupported expression.** With that line the definition is accepted, and `#logic_pair_source` then refuses it: "unsupported constant `Plan.mk`" |
| A plan as nested pairs | `#logic_graph` asks for `#logic_pair_source` first, then gives the right statement. `#logic_neg_table` refuses: the graph "writes no record" | One number as the result. I chose Ada's Monday. The reply names the other nine, so nothing is lost for a reader |
| The constraints as a function, used by each question | Accepted, but with no `graph_iff`, and each request is "undecided" | The whole week written out in each of three queries |
| A whole plan coded as one number, 12100 | "maximum recursion depth has been reached" in `Request.value` | The plan as ten inputs |
| `def ask … := week.replyAny …` | "Failed to find LCNF signature for week.replyAny" | `noncomputable def`. The message doesn't say so |

**One mistake was accepted.** I wrote guards, then choices, without brackets: `g &> a <|> b`. It means `(g &> a) <|> b`, so the second choice had no constraints, and the reply was a plan with no hours at all. The reply was right for what I had written. The generated statement shows the mistake to someone who reads it closely (`loose` and `bracketed` in the tests).

**What isn't part of the problem**, for `week`: the 13 inputs named a second time in `#logic_graph`; the list of rules; the run, `⟨0, defaultSchedule, 2⟩`; the artificial result; and the wrapping of a request. The rules matter:

| Rules | Without Ben's Thursday |
| --- | --- |
| `[guardAtom, letFree, valueGuard]`, as in the tutorial's first example | unanswered, and the reason names the missing rule `guardsClash`, which is helpful |
| `[guardAtom, letFree, freeN, valueClash, guardsClash]` | stopped at Lean's limit |
| `[guardAtom, letFree, valueClash, guardsClash, freeN]` | answered |

The last two are the same rules in another order, and nothing tells a user that the order matters.

A change of capacity needs none of this: `{ base with benThu := 0 }`. Asking for another plan needs 20 choices, one for each number less and one for each more, and the rule `alternatives`.

## 3. Does the explanation name the conflict?

**No.** Here is all that is wrong on Thursday: Ada has 1 hour, Ben has none, and 2 are needed.

| | What it says |
| --- | --- |
| `#logic_neg_show` | "every case is refuted", then a tree of 46 nodes that begins with Monday, cut after 12. Guards are numbered and not quoted |
| Evidence written by hand, for `#logic_neg_confirm` | guards 9, 10 and 11, once each. Checked in 0.1 s |
| Step M30's finder | guards 9, 10 and 11 |

Without Ben's Tuesday nine constraints conflict over four days, and there the finder gives the same nine that I had worked out by hand.

Two smaller things. `#logic_neg_confirm` without evidence finds nothing for Thursday: "it needs 3556 combinations". And the explanation counts guards from 1, while evidence counts them from 0.

## 4. Times

`weeks.py` asks about 26 weeks: `base`, each number one less and one more, and Ben away on Tuesday. By the enumeration 18 have a plan and 8 don't.

| Hours needed a day | Answered | With a plan | Without a plan |
| --- | ---: | --- | --- |
| 2 | 26 of 26 | 1.2 to 1.9 s | 4.0 to 4.9 s |
| 8 | 14 of 26 | 13 of 18, 1.2 to 5.3 s | 1 of 8, 4.7 s |

A request that isn't answered ends after 16 s with Lean's own message, which suggests a higher `maxHeartbeats`. It says nothing about the week.

**Step M30's finder** on the same 26 weeks, with 2, 4, 8, 16 and 120 hours a day: **130 of 130 right, a median of 0.7 ms and at most 1.5 ms**. It runs in the interpreter here. The size of the numbers makes no difference to it, since it adds constraints up and doesn't try cases. Its answers are checked: a plan against the constraints, a conflict by step M23's check. **This is the search alone.** A command would also read the request and have the kernel check the evidence. By hand, that check took 0.1 s for the week without Thursday at 2, 4, 8 and 16 hours a day.

**Is a plan the only one?** "Is there a plan besides this one?", where there is none, is the most expensive request here. It stops at the limit after 16 s. With twenty times the limit it is proved in 59 s.

Building the client takes 36 s, of which `other` with its 20 choices takes 19 s and `week` 5 s. From nothing the library took 4.5 minutes.

## 5. What I would change, for Tim to decide

1. **Let the command ask step M30's finder.** Step M39 advised asking it only after today's search has found nothing. On this client that comes too late: the search stops the whole command at Lean's limit. So it should go first where a "no" is looked for, or the search needs a limit of its own that leaves time for the finder. Step M39 also asked for a limit on the finder's numbers. Steps M92 and M113 have since built finders with one. **The next step I propose** is to try this in a copy, on this client and on the examples that step M39 used, before anything is adopted.
2. **Quote the constraints in a "no"**: "these can't all hold: `aThu ≤ adaThu`, `bThu ≤ benThu`, `need ≤ aThu + bThu`". The finder supplies the list, and step M108 proves that such a list is enough.
3. **Defaults** for the rules and the run, so that `#logic_neg_table week` is a whole line.
4. **A warning** where `<|>` follows `&>` without brackets.
5. **Results with several fields** in `#logic_neg_table`. This is the largest piece of work, and the reply's names make it the least urgent.

## 6. Checks

Run locally: `lake build --wfail` (3,051 jobs), `lake test`, `lake exe coverage`, `lake exe inventory`, the text checks `scripts/check-*.sh`, `import-bounds.py`, and `mypy --strict` on the script. Left to CI: the self-tests, `scripts/test-checks.sh`.

**Machine:** a cloud container with 4 processors and 15 GB. The times of section 1 are from one run of the whole file. In section 4 four processes ran at once. Each request was timed once, so differences of a few tenths of a second mean nothing.

**Trusted:** for the theorems, Lean's kernel. For the times and the enumeration, also the compiler and the script. At 120 hours a day the script takes the answer from the same week with 2 hours a day, since the constraints form a network, where whole-number solutions exist whenever fractional ones do.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `LU1Tests`.
