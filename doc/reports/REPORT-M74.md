# Report: step M74 (large public inputs as numbers, through a command)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-754.md`, M74 (PR 811) · base: main ebae4568, Lean 4.36.0 · module: `Cleap/Bridge/M74Inputs.lean` · tests: `Cleap/Tests/M74Tests.lean` · trace: `doc/trace/M74.md` · the protocol was fixed first, in `scripts/m74/PROTOCOL.md`

**If the check of a supplied point gets the client's public inputs as numbers, it takes about 20 ms at any size.** That holds for 30,000 and for 10^30. A binary check alone (step M50) doesn't help here, because it first counts the successors of the inputs.

**No type has to change for that.** The command that builds the proof must pass the numbers on, where the request writes them as numbers. The claim is about the same source value as before.

**`#logic_neg_show` isn't helped.** It also searches, and the search reads the inputs as successors. From 30,000 it stops at Lean's recursion depth, even if no guard reads the large input.

This is a trial. No table and no command changes, and whether anything is adopted is for Tim to decide.

## 1. What was compared

A private client with three generated queries, and a private command. It states `Derives (Inp.env (query.input …)) query.body value`, proves it from supplied private numbers, or names the first guard that fails. **The statement is the same in each way:**

| Way | Check | Public inputs |
| --- | --- | --- |
| `old` | in successors | successors |
| `checker` | in binary, step M50's | counted once from the environment |
| `inputs` | the same | the client's numbers, in `Supplied` |

## 2. Times

The kernel's time in milliseconds, the median of three:

| Request | Way | N = 3 | 300 | 3,000 | 30,000 | 10^30 |
| --- | --- | --- | --- | --- | --- | --- |
| accepted, inputs N and 2N | `old` | 14 | 148 | depth limit | over 60 s | Lean ends |
| | `checker` | 13 | 72 | 726 | over 60 s | Lean ends |
| | `inputs` | 12 | 12 | 12 | 12 | 13 |
| the two inputs swapped | `old` | 13 | 127 | 1,208 | over 60 s | Lean ends |
| | `checker` | 13 | 126 | 1,193 | over 60 s | Lean ends |
| | `inputs` | 10 | 10 | 10 | 10 | 11 |
| only the last guard fails | `old` | 20 | 78 | 709 | 4,239 | Lean ends |
| | `checker` | 19 | 74 | 713 | 4,259 | Lean ends |
| | `inputs` | 17 | 18 | 18 | 18 | 18 |
| a large input that no guard reads | `old` | 13 | 14 | 14 | 14 | 15 |
| | `checker` | 12 | 13 | 12 | 12 | 13 |
| | `inputs` | 11 | 12 | 11 | 12 | 12 |

- **Every other step is small at any size:** 0.7 to 1.0 ms to elaborate the request, 0.3 to 0.5 ms to build statement and proof, and 1.0 to 1.4 ms to print a result.
- **An input that no guard reads costs nothing in any way**, also at 10^30. The kernel never looks at it.
- **"Lean ends"** means that the process stopped itself (abort) under the limit of 9 GB of address space. A lone process was used for each request, so nothing else was lost.
- **"Depth limit":** the kernel reports a deep recursion with Lean's default `maxRecDepth`. The old check takes 1.0 s with 2,000 and 4,000.
- **All other requests that end, end alike**, 19 of 20. The twentieth is that depth limit.

`#logic_neg_show`, the whole command, for the same requests:

| Request | N = 3 | 300 | 3,000 | 30,000 | 10^30 |
| --- | --- | --- | --- | --- | --- |
| accepted, inputs N and 2N | 91 | 663 | 6,294 | depth limit after 2,060 | the same |
| a large input that no guard reads | 86 | 157 | 692 | depth limit after 1,983 | the same |

## 3. What is proved

`Supplied` holds an environment, its numbers, and the proof that they belong together. `Supplied.add` takes a number and puts the source's own value `Val.ofNat u` into the environment. Nobody has to compute that value.

| Theorem | Says |
| --- | --- |
| `Supplied.value`, `any` | an accepted point is a result of the original term, for the source's own environment |
| `Supplied.same_result` | on every term, the same points are accepted with the same result as by the check in successors |
| `Supplied.same_refusal` | on every term, the same first guard is named |
| `Supplied.same_read` | the numbers are the ones that counting would give |

`M74Tests` has a claim, a swapped request, a wrong last guard and an unread input, each with 10^30.

## 4. For Tim to decide

The rule fixed before was: at least ten times faster than `checker` at 30,000 in the kernel, and never more than 5 ms slower at 3 and 300. **`inputs` meets it.** At 30,000 it is about 230 times faster on the one request that `checker` finishes and reads the input for, and it is no slower at the small sizes.

- **P1. The smallest change.** A command that checks supplied points builds `Supplied` from the numbers in the request, and otherwise counts as step M50 does. `Env`, `Inp`, `Val`, the claims and the client's syntax stay. I recommend it for the day when such a command exists. Today none does: supplied points are checked by definitions and theorems only.
- **P2. Nothing for `#logic_neg_show` yet.** There the search and the rules would have to read numbers too (`numIx`). That is a larger change of the search, and a study of its own.

## 5. Checks

**Commands:** `scripts/m74/run.sh DIR`, about ten minutes. **Raw data:** `scripts/m74/raw.tsv`, `summary.txt`.

**Machine:** a cloud container with 4 processors and 15 GB, Intel Xeon at 2.60 GHz, doing nothing else.

**Assumptions:** none beyond the theorems' own. **Axioms:** `propext` and `Quot.sound` at most. **Trusted:** Lean's kernel, and the clock.

**First failure:** `accepted` by `old` at 3,000, by the depth limit.

**Open:** how large the inputs in real requests are. The checked-in ones are small.
