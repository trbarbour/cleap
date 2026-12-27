# Protocol of step M120: what reading a reply costs

Brief: `doc/TASK-LEAN-AFTER-976.md`, M120 (PR 1017). Written after a pilot of four requests, which showed that the programs work, and before the measurements. Baseline: `main` at e65d299e, which has M81A (PR 913) and M103 (PR 960). Lean 4.36.0.
The brief says "avoid pending M103". M103 has landed since, so the command under study has it.

**Kept as it is:** the search for evidence, the check of the whole reply, the message.

**Requests:** the 216 client requests of step M33. The pilot's four are among them: `between(3, 1) any`, `part(100, 60, 60) any`, `under(100, 200) 49`, `control() any`.

**Measurements**, nothing else running:

- `read`, three rounds: four ways to read the same parts of the same term, in turned order, each with empty caches. In the first round also the parts of one reading one after another, decoding, the message, and the kernel's replay of the whole displayed reply by one equation (the command's) and by one for each part.
- `command`, two rounds: the whole command as it is, and with two other ways of reading.
- `each`: every part read for itself, also the rule left out, which the command doesn't read at first.

**What must hold:** all ways give the same literal, both proofs are accepted or both refused, and all messages are the same, byte for byte. Otherwise the run stops.

**What counts.** Heartbeats (what is allocated) say where the work is. Times decide: medians over the rounds.

- **A way is worth proposing** if the whole command takes at least 5% less time for all requests or at the median, and no request is more than 100 ms slower at the median (`doc/DECISION-M103.md`).
- A request that is more than 100 ms slower is run eight more times, and is named if it stays so.
- My expectation: `record` saves a fixed few milliseconds; `apart` costs about twice as much; the kernel doesn't care.

**Failures**, in the tests: a table whose names don't reduce, and too little depth. Which parts can still be read?
