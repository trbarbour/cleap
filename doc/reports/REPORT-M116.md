# Step M116: a check that ran out of resources, and bad evidence

Brief: `doc/TASK-LEAN-AFTER-976.md`, M116. Base: d4b040b4e08da41f331411834f5893cb8300a5ec, before the adoption of M107's `numbers.patch`. Nothing here changes `#logic_neg_confirm`, and no command uses the new module.

## 1. Result

`#logic_neg_confirm` never named a wrong line, at any limit that was tried. But a caller can't tell a stopped check from bad evidence: **with the public number 5,001, right and wrong evidence get the same three lines**,
"maximum recursion depth has been reached". Of 46 requests 25 end that way. In 17 of them the kernel had rejected the evidence. In the other 8 it had said nothing, and 2 of those have right evidence.

The private harness (`Cleap/Bridge/M116Stops.lean`) tells the cases apart, by constructors and never by the text of a message. It gives each stage its own limits. It made no wrong claim in 1,098 counted answers. Accepted
evidence costs the same as with the command. A refusal costs about 40% more, for a kernel proof of the reason.

Three facts about Lean 4.36 came up that matter for any caller:

1. **The kernel's count of heartbeats goes on from one check to the next on the same thread.** A limit that is enough for one check stops the seventh equal one. So a second try in the same command can fail at once.
2. **The kernel's own limits are ordinary errors.** `Exception.isRuntime` is false for them, so a caller that asks Lean whether it was a limit gets "no".
3. **An interruption isn't rolled back** by `Cleap.Meta.Atomic.atomically` around a command. The axiom by which Lean replaces a rejected theorem can stay. Lean drops that environment with the interrupted command, so no file
   is affected. Only a program that catches the interruption and goes on would see it.

## 2. What a caller sees today

The command checks in the kernel. After any error of the check it reads a reason by reduction. An error of that reading replaces the first one.

| Check | Reading | The command says | The harness says |
| --- | --- | --- | --- |
| proved | not needed | the theorem | `accepted` |
| rejected | a reason | the reason | `refused`, once the kernel has proved the reason, else `unexplained` |
| rejected | stopped at a limit | the limit of the reading | `unexplained`, with the limit |
| stopped at a limit | a reason | the reason, as if the check had finished | `refused`, once the kernel has proved the reason, else `undecided` |
| stopped at a limit | stopped at a limit | the limit of the reading | `undecided`, with the limit of the check |
| stopped at a limit | no reason, as the evidence is right | the kernel's error | `undecided`, with the limit |
| interrupted, at any stage | | nothing: the exception goes through | the same |

The fourth and the sixth row come from calls of the command's two functions with limits of their own. No request here reached them through the command, where both stages share the limits. In the fourth, the reason rests on
reduction outside the kernel. It was right each time.

A missing entry in the table is found before any number is read: 1 ms for the check and 1 ms for the reading, at every public number.

## 3. What the harness's words rest on

- `refused`, `refusedAny`: a proved `refusal? … = some why` excludes `confirm … = true`. So a reason is never given for right evidence, whatever stopped.
- `line_sound`, `line_sound_value`: the line in a proved reason doesn't follow, for the reason given, and every line before it does.
- `undecided` and `unexplained` have no proof. They name a limit or say that no reason was read. A memory limit has a constructor of its own, and no test reached it.
- An interruption is thrown, and is no constructor.

Axioms: `propext` and `Quot.sound`, pinned in `M116Tests`.

**A trap in the harness itself.** The kernel's check is a pure function. When it stood inside the task that should run it, the compiler moved it out, onto the caller's thread, and the separate count was gone. Nothing failed but
the test that repeats one check twelve times. `checkHere` is therefore a function of its own that is never inlined.

## 4. Tests

`Cleap/Bridge/M116Tests.lean`: the command's words for right and wrong evidence (the same until step M107A); each stage stopped by depth and by heartbeats; a check that stops and a reason that is still proved; an entry that is missing; evidence of another scope; a
requested value; a public number given by a computation (`counted 300`); a computed derivation of 102 lines, wrong early, late or not at all; an interruption at each stage; and the same name after a refusal, a stop and an
interruption. A second theorem of that name is refused.

## 5. Measurements

`scripts/m116/run.sh`, with the questions, requests and rules fixed in `PROTOCOL.md` before the run. One machine, nothing else running, 10 minutes. The numbers 701, 1,301, 3,301 and 7,001 and the chain of 250 lines weren't used before.

| 46 requests | Accepted | A reason | Rejected, no reason | Undecided | "Limit" |
| --- | --: | --: | --: | --: | --: |
| the command | 9 | 12 | | | 25 |
| the harness, usual limits | 9 | 12 | 17 | 8 | |
| the harness, depth 20,000 for the reading alone | 9 | 29 | 0 | 8 | |

Whole commands, compiled, medians of three. The harness doesn't add the theorem.

| | Requests | Harness / command | Range |
| --- | --: | --: | --- |
| accepted | 9 | 0.93 | 0.76 to 1.38 |
| a reason | 12 | 1.39 | 1.16 to 1.86 |
| "limit", usual limits | 25 | 1.03 | 0.71 to 1.26 |
| "limit", deeper reading | 25 | 2.48 | 1.43 to 3.47 |

The largest single run: 6.4 s for the command, 6.3 s for the harness, and 13.4 s with the deeper reading, all on a chain of 402 lines that is wrong in line 399.

The stages alone (one run each; ms and millions of small allocations, which is what Lean's heartbeats count):

| Request | Check by the kernel | Reading | Proof of the reason |
| --- | --: | --: | --: |
| number 2,001, wrong first line | 237, 1.7 | 244, 4.0 | 245, 1.7 |
| number 3,301, wrong first line | 554, 2.7 | 600, 6.6 | 489, 2.7 |
| chain of 402, wrong in line 399 | 3,884, 25 | 3,604, 53 | 3,832, 25 |

So the proof of a reason costs as much as the check. Bytes weren't measured.

**The grid.** 30 requests under 32 choices of limits, 960 answers: no wrong claim. Accepted 72 (of 192 with right evidence, the others undecided), a proved reason 324, rejected without a reason 159, undecided 405.

**Interruption.** Ten runs on chains of 402 lines, stopped after 50 to 2,500 ms: each ended as an interruption with no constant left. It arrived 17 to 1,008 ms late.

After the review the run was repeated with every repetition kept (`PROTOCOL.md`, at the end). The answers were the same. The times here are those of the first run.

By the protocol's rules the harness passes: no wrong claim, and no loss on accepted evidence.

## 6. Limits of this

- Two queries, one of them for a single request, and synthetic derivations. "Never a wrong line" is proved for the harness. For the command it is an observation.
- The times vary by a third between runs, so the 0.93 isn't a gain.
- **Changed since by step M107A** (PR 1050, the narrower form of M107's `numbers.patch`). The command now reads the reason at large public numbers. Right evidence above the depth limit still ends in an error, and it is
  now the kernel's own: "(kernel) deep recursion detected". The first two pins of the test file say so. The counts and times in this report are from before, and weren't taken again.

## 7. First unmet obligation

`#logic_neg_confirm` doesn't say that a check was stopped. The smallest repair is one sentence: where the kernel's exception is a limit and no reason is read, say "the check stopped at …. This says nothing about the evidence". It
needs no harness, no second proof and no change of what is accepted. It is a public message, so it is Tim's to decide, after M107's change has landed.

## 8. Checks

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`,
`check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `mypy --strict` on `summary.py`. **Left to CI:** `scripts/test-checks.sh`.
