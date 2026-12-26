# Report: step M91 (where a found point reads the public inputs)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-811.md`, M91 (PR 867) · base: main 5205527c, Lean 4.36.0 · module: `Cleap/Bridge/M91Read.lean` · tests: `Cleap/Tests/M91Tests.lean` · trace: `doc/trace/M91.md` · protocol, fixed before the main run: `scripts/m91/PROTOCOL.md`

**A large input that no guard reads is counted in one place only: the test that the input is total.** Without that test the whole command takes 160 ms at any size, also at 10^30. Today it takes 0.8 s at 3,000 and gives up at 30,000. The reply is proved to be the same.

**A large input that a guard reads is counted by every part of the command.** Numbers for the search alone, or for the check alone, save at most 2% at 3,000, because the other part still counts. With numbers for both, a found point takes 25 to 28 ms at any size instead of 375 ms at 3,000.

This is a study. No table, rule or command changes, and whether anything is adopted is for Tim to decide.

## 1. The request

Two private numbers `a` and `b` with `LO ≤ a ≤ b`, the result `a + b`, and an input `Z` that no guard reads. The command finds `a = b = LO` itself. A public input `n` stands in the request as `Val.ofNat n`, which the kernel unfolds into `n` successors when something reads it.

## 2. An input that no guard reads

Milliseconds, `LO` = 2:

| What the kernel evaluates | Z = 3 | 300 | 3,000 | 30,000 | 10^30 |
| --- | --- | --- | --- | --- | --- |
| is the input total? | 0.8 | 26 | 275 | 2,966 | Lean ends |
| the same, from the client's numbers | 0.4 | 0.3 | 0.4 | 0.4 | 0.3 |
| a found point, as today | 27 | 28 | 26 | 28 | 26 |

All other parts (rules, exactness, search, check, requested value, rules left out) are flat too. The whole command, asked for any result:

| | Z = 3 | 300 | 3,000 | 30,000 | 10^30 |
| --- | --- | --- | --- | --- | --- |
| `#logic_neg_show` today | 173 | 250 | 828 | recursion depth, after 2,001 | the same, after 2,028 |
| on the reply without the test | 165 | 164 | 161 | 158 | 163 |

The message is the same in both rows wherever today's command gives one. The first row was run once, the second three times (median).

## 3. An input that a guard reads

Milliseconds, `Z` = 3. "Depth": the kernel reports a deep recursion with Lean's normal limits.

| What the kernel evaluates | LO = 2 | 300 | 3,000 | 30,000 | 10^30 |
| --- | --- | --- | --- | --- | --- |
| only counting `LO` | 0.6 | 27 | 339 | depth | depth |
| the rules | 34 | 62 | 388 | depth | depth |
| may they say that no rule applies? | 31 | 58 | 383 | depth | depth |
| search | 13 | 42 | 367 | depth | depth |
| check | 17 | 45 | 369 | depth | depth |
| search and check of a requested value | 30 | 91 | depth | depth | depth |
| the rules beside the table | 60 | 85 | 396 | depth | depth |
| search, from numbers | 12 | 11 | 11 | 11 | 11 |
| check, from numbers | 16 | 17 | 15 | 17 | 17 |

Each part counts for itself when it runs alone. The proof that `2 LO` is a result runs the search and then the check:

| Way | LO = 2 | 300 | 3,000 | 30,000 | 10^30 |
| --- | --- | --- | --- | --- | --- |
| as today | 27 | 58 | 375 | depth | depth |
| numbers for the search only | 27 | 56 | 373 | depth | depth |
| numbers for the check only | 43 | 58 | 368 | depth | depth |
| the same numbers for both | 28 | 25 | 25 | 28 | 26 |

**Today counts once, not twice.** Inside one proof the kernel remembers a number that it has counted, so the second reader costs little. That is why a repair of one reader gains nothing. The protocol asked for a third at 3,000 before a change at one place is worth a proposal. Neither place comes near it.

The whole command takes 0.51 s at 300 and 3.8 s at 3,000 for any result, and 1.0 s at 300 for the requested value. Without the test for totality it still takes 3.4 s at 3,000. From 30,000 it gives up in every form.

## 4. Other inputs and wrong readings

- **An input that isn't written as a number** is counted, as today (`ofEnv`, `push`). It can stand beside inputs that are written as numbers, and those aren't counted.
- **An unknown input** gets no number. The input isn't called total then. A guard that reads it fails in the check, as today.
- **A wrong reading is refused, and only a wrong one** (`claim_none`). Without that proof a reading that is one too large would find another point, which `M91Tests` shows.
- **A comparison has to count.** Refusing `LO + 1` for `LO` takes the kernel 12 ms at 2, 118 ms at 300 and 1.1 s at 3,000, and from 30,000 it stops at the depth limit. That stops the proof too, so nothing wrong is accepted. So a command should take the numbers from the request itself, as `Supplied.add` does (step M74), and not check numbers from elsewhere.

## 5. What still counts

`readers.txt` lists the definitions that read a number of an environment directly. There are 16 for each kind of request, and 125 or 126 definitions between them and the reply take an environment and hand it on:

- the input's own test: `decTotal`, `envIsTotal`;
- the search: `numIx`; the check: `M50Numbers.read`;
- the finders for a requested value or for one input: `candidate?`, `reachBin`, `fixed?`, `valueCons`, `fibre?`, `numOf`, `oneRead?`;
- the rules: `AbsCases.splitN`, `AbsRules.split`, `ValRule.constOut?`, `ValRule.img?`, `linVal`;
- the older witness search: `lawOne`, `resVal`.

The result is a value in successors as well. At `LO` = 3,000 the command for the requested value 6,000 stops at the recursion depth, though the command for any result answers.

## 6. What is proved

| Theorem | Says |
| --- | --- |
| `numIx_eq` | for every environment, the searches' reading is a lookup in the numbers |
| `found_same` | any two correct readings give the same point and the same result, or none |
| `found_command` | that is what the command's first search and check give |
| `found_derives` | a found point is a result of the original term, for the source's own environment |
| `total_of`, `total_input` | numbers for all inputs show that the input is total |
| `settled_eq` | for a total input, the reply is the reply without the test |

They use at most `propext` and `Quot.sound`.

## 7. Proposals

- **P1, for unread inputs: skip the test for totality where the request writes all inputs as numbers.** *Adopted:* Tim agreed on 26 December 2026, and step M103 built it (`REPORT-M103.md`). This is the smallest coherent change. The command would evaluate `settled` instead of the generated reply, with `total_input` as the evidence and `settled_eq` for the claim about the user's own reply. Inputs of another form keep today's test. No type, table or rule changes. The confirmation of the whole reply must go through `settled_eq` as well. I haven't built that, and I tried only the request for any result. Its cost for small inputs has to be measured on the 216 client requests of step M81.
- **P2, for inputs that a guard reads: all readers of section 5, or none.** The natural form is to hand `Supplied Γ` (environment, numbers and proof) from the request to each reader instead of `Env Γ`. That touches about 125 definitions and their theorems. I don't recommend it until real requests with inputs in the thousands turn up. A finder alone, outside the command, can use `found?` today.

## 8. Limits

- One request, with two private numbers. Others will have other constants, but the readers are the same.
- One machine, one job. Differences of a few milliseconds mean nothing: the 43 ms at `LO` = 2 for "numbers for the check only" is such a case.
- "Lean ends" means that the process stopped itself under the limit of 9 GB of address space.
- Repeat: `scripts/m91/run.sh DIR`, about ten minutes on a quiet machine.
