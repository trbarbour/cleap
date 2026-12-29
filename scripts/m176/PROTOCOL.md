# Step M176: what is measured, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-1314.md`, M176 (PR 1379). Base: 5a3df3da925f27308e7ec899c02aec2e32423e3e. No public command, limit, default or form of evidence changes.

**The question.** Where does the time before the kernel's check go, and does a literal without zeros save it, or a faster reader of today's text?

**The ways.** All three give their evidence to `#logic_neg_confirm` itself:

- `today`: the evidence as it is written now, elaborated by Lean;
- `written`: the same text in `written% (…)`, which reads the syntax and builds the same term;
- `sparse`: `.guards (sparse% n …)`, where each row lists its numbers that aren't 0. The term is the same again.

**What is timed**, under Lean's ordinary limits, on a machine that does nothing else, in five rounds with an order that turns, after one round that isn't counted:

- `whole`: from the text to the message, with `parse` as a part of it;
- the parts `request`, `evidence` (elaboration), `check` (the kernel) and `rest`, by step M159's copy of the command with today's public check, and the heartbeats until the evidence is read and until the check ends;
- `bound by let`: the last row is bound by `let`, so `written%` reads the syntax for nothing and leaves the evidence to Lean. This is the cost where it doesn't help;
- three rounds each: line 0 wrong, and the last line wrong;
- the peak memory of a process that runs one command, less the one that only declares the request (`load`), three times each;
- `limits`: what each way answers under Lean's ordinary limits, on requests that grow.

**The requests**

- *held*: 20 that no earlier step has measured (`requests.py held`); three of them were in the trial;
- *known*: the seven bakeries and exams of step M166A;
- *short*: step M159's 623 derivations with 1 to 15 lines, three rounds, the whole command, and one round of each wrong line;
- *limits*: `requests.py limits`, bakeries of 120 to 260 days, 11 and 12 exams;
- *memory*: `bakery-91`, `exams-9`, `dense-90-95`.

**Conditions**

1. The same messages, theorem and axioms from the three ways, everywhere but in `limits`. The run ends at a difference.
2. `written` takes at most 0.75 of the time of `today` for the whole command on each bakery and exam from 45 lines on, and at most 1.02 on the short ones together.
3. No median more than 100 ms slower than `today`, for any way and anything timed as a whole command. Every one is named.
4. Where `written` leaves the evidence to Lean, it costs at most 3% more in the sum over all requests.
5. No request needs more heartbeats than `today`, and none is accepted by `today` and not by the others.
6. At most 5% more memory than `today`.
7. **The new form is worth its syntax only if** `sparse` takes at most 0.90 of the time of `written` on each bakery and exam from 45 lines on.

**The trial** had `bakery-24` and `dense-28-95` with two rounds, and three requests of *limits*. `evidence` took 4 and 9 ms in place of 128 and 99, the check the same as today, the whole command 0.55 to 0.85 of today. **Expected:** 1 to 6 hold and 7 fails.

## Changed during the run

**The first counted run ended at `exams-10` with the last line wrong**, by condition 1. Today's command and `written` both refuse the evidence and both can't read the reason, but today's reading stops at the heartbeats and that of `written` at the recursion depth, because it has more heartbeats left. So the words differ in the limit that they quote. Condition 1 fails there and is reported as failed.
From then on such a difference is written to a file in place of ending the run, and only where the evidence is refused by both ways and one of the two messages quotes a limit. The five bakeries of *held* are kept from the first run. The rest of *held*, from `exams-10` on, and all other parts were run after the change. No condition was changed.

**What `bound by let` measures.** I had meant it to make `written%` read nearly everything before it gives up. In fact the evidence begins with `let`, so `written%` gives up at once, and both ways then do the same work. Mode `look` was added after the run for the case that I had meant: evidence that is written out but for its very last word. It times the reading alone.
Mode `let` was added too, for the four requests that seemed over 100 ms slower there.

**The reader changed after the run, in its form only.** `scripts/check-forbidden.sh` doesn't allow `partial def` here, and I saw that only after the run. Six functions were rewritten without it: brackets are taken off in a loop of at most 16, and the halving of long lists counts down. The terms are the same (tests). `after.tsv` has `bakery-48` and `dense-90-95` with the final reader, three rounds of everything. I had asked for `bakery-91` too, and that run was cut by a time limit that I had set.

**Since step M176A** `#logic_neg_confirm` reads its evidence directly, so `Runs.lean` gives the three ways to `#m176_before`, the command as it was. The recorded run gave them to `#logic_neg_confirm` itself, which was the same.
