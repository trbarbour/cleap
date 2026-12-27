# Protocol of step M129: a proof for inputs that are pairs of written numbers

Brief: `doc/TASK-LEAN-AFTER-1017.md`, M129 (PR 1033). Written after a pilot, which showed that the programs work, and before the measurements. Base: 6e98e1c3dd945540de99df884d82dddcf21c889b (#1021), Lean 4.36.0.

**Three ways:** `today` (the command: step M103's proof, which knows no pairs, else the test), and this step's proof in two forms, `steps` and `tree`. The rest of the command is the same.

**Requests**, five rounds in one process, in turned order: the six of the 216 client requests whose input is a pair, one by one. One of them has an unknown. And four with a large number that the guard doesn't read: 10^30 twice, 3,000, and one more than 10^30, which isn't written as a number.

**Shapes**, without a query, since no generated query takes a pair of pairs: 2, 8, 32 and 64 inputs or pairs; five rounds. `numbers` is step M103's own case, so both can be compared there. `comb` is as uneven as can be. `twice` has every part twice, so its tree has 2^64 leaves. `huge` has 10^30 at each leaf.

**What must hold:** the same message in all ways where the command answers; no proof for the unknown and for the number written as a successor; every proof accepted.

**What counts:**

- The size of a proof and the kernel's heartbeats, against step M103's proof on `numbers`. **Limit:** at most 20% more work for the kernel than M103's.
- **Requests:** none more than 100 ms slower at the median (`doc/DECISION-M103.md`).
- **My expectation:** nothing for the six, whose numbers are small. A large number that isn't read is answered at once. `steps` grows with the square of the depth as a tree, but not when equal parts count once.
- A pilot run ended with its memory used up: the kernel, asked to run the test itself, counted 10^30. So the test isn't run for `huge`.

Time for all: about two minutes.
