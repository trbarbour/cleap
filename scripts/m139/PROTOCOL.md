# Step M139: what is compared, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-1033.md`, M139. Base: a285efb5781693d7e34ccd12d0dda2b65eb11412, which has the message for a stopped check (M128A). No command, limit or message changes.

**The question.** The kernel stops at a limit, and reduction in `Meta` still finds a wrong line. The command then says "refused". Can that rest on a proof, and what does the proof cost?

**The ways.** `#logic_neg_confirm` itself, and `M139Stop.confirm` with each route: `raw` (as the command), `whole` (the kernel computes the command's own refusal, step M132) and `linked` (the kernel computes the equal refusal from the numbers, and checks the theorem that links them). All at Lean's usual limits: depth 512, 200,000
thousand heartbeats, for each stage.

**The requests.** The 46 of step M116, with its chains of 100, 250 and 400 lines. Twelve more whose check stops: `boxes` at 20,001 and 1,000,000,001 with right evidence and three kinds of wrong evidence, chains of 50 and 100 lines at 5,001 with the last copy wrong, the right chain of 100 there, and a request about one value of 20,001.

**Claims.**

1. No wrong claim: right evidence is never refused, wrong evidence never accepted, and a named line is the right one.
2. `raw` answers as the command does, on every request.
3. After a stop, `whole` and `linked` say a reason only as proved. Elsewhere they answer as `raw` does.
4. Accepted evidence leaves the constants and entries that the command leaves. No other answer leaves anything.
5. No answer changes between runs.

**Reported, not claimed:** how many of the reasons that `raw` gives after a stop each route proves.

**Time.** The whole command, installation included. Each way once uncounted and then three times, in an order that rotates. Compared at the median. 5% is a gain or a loss, and a request that is 100 ms slower than the command is named. Such a request runs again with `ONLY`, twice.

A small trial before this text showed that `linked` proves the reason at 5,001 and 1,000,000,001, that `whole` doesn't, and that the chain of 100 lines at 5,001 takes about 0.3 s longer with `linked`.
