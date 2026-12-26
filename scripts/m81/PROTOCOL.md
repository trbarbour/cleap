# Protocol of step M81: the displayed record, confirmed without the search for a rule left out

Brief: `doc/TASK-LEAN-AFTER-754.md`, M81. Base: main with steps M65 (PR 794) and M67 (PR 804) joined.

Written before the comparison. Before it, one round of five client requests was run (the four where step M65's `exact` loses most, and `chased() 1`), while builds ran. On
`three(4, 1) any` it showed that guards can have no fractions though the search for a sum misses that. Evidence for this case, `run`, was added then.

## The question

Step M65's `core` confirms a reply faster, but it accepts a record that hides a rule that would have answered. `exact` hides nothing, and repeats the search for such a rule, once in `Meta` and
once in the kernel. What is the weakest equation that fixes the message and each claim? Can it be proved without that search?

## Arms

`today`, `exact` and `core` are step M65's. `shown` is this step's: read the record of `core`, find fractions that satisfy the guards, and have the kernel check `core` and this
evidence. The theorem gives the equation with the whole reply, the same as `exact`. Where the kernel doesn't accept the evidence, `exact` follows, and its time counts.

## Requests

1. **Client:** step M33's 216, by each arm in one process, four rounds, the order of arms turned by one each round. The median counts.
2. Requests on which `shown` or `exact` loses more than 30 ms against `today` there: eight more rounds, and all twelve count.
3. **Generated:** the 63 of step M65, among them the 19 that today's command can't show. Each arm in a new process, once, 150 s at most. What isn't shown is counted by its reason.
4. **Controls:** each client request with one part of the record changed (step M65's nine kinds, and each other true explanation), with the evidence for the right record. Every changed record must be
   refused, also one that hides a rule left out or names another. Every right one must be accepted, or read as a whole.

## The rule

Step M65's gate stays: the same message everywhere, no request lost, the median over the client requests lower by a fifth at least, and **no client request more than 100 ms slower than
`today`** at its median. If `shown` passes, it is proposed. If it fails only
there, the requests are named, and Tim decides. There is no fallback to running the search as a program.

## Changes after this was fixed

- **`shown` was changed after the four client rounds.** Three requests name a rule left out. There `shown` asked the kernel about evidence that can't exist, and then read and confirmed the whole
  record: so two of them were over 100 ms slower than today. Now an ordinary program, and one small reduction, tell beforehand that the rule would answer, and the kernel is asked once.
- That changes the path of the 29 requests whose status isn't an answer. All of them are timed again, by all arms, with the slow ones: eight rounds. For these 29 only those rounds count.
- The controls don't depend on this change: they use the evidence and the theorem, not the way to them.
- **The 19 hard generated requests run three at a time.** The first 12 runs took ten minutes one at a time, and each ended without a reply. Only how they end counts, so all 19 started again
  this way. The other 44 are timed one at a time, as planned.
- Memory ran out once in that part: `equalities:86() 0` by `exact` was ended, and run again alone.
