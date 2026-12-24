# Report: step REP9 (which observations suffice when a client can demand a constructor and continue?)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-476.md`, REP9 · Started from `c524fd6` · New modules `Cleap/Bridge/REP9Source.lean`, `REP9Mark.lean`, `REP9Demand.lean`, `REP9Basis.lean` · Tests `Cleap/Tests/REP9Independent.lean`, `REP9Sequences.lean` · Search `scripts/rep9/enumerate.lean` · Trace `doc/trace/REP9.md`

## 1. Answer

**For a pair of bits, five tests decide every client: the four of step REP5 and the constructor alone.** Suppose that two closed programs agree on the whole pair, on `p.1`, on `p.2`, on `match p with | (_, _) => false`, and when a client that shares the pair asks for the second bit before the first. Then they agree under every client, which may demand the constructor, go on, and use the pair in any order and as often as it likes (`five_iff`). The converse is immediate, since the tests are clients. None of the five can be left out.

**Demanding the constructor before, between or after other demands tells nothing more.** What such a client sees is a function of what the client without that demand sees (`asked_known`), as long as something else is demanded. The constructor matters when a client stops there, or when it does something of its own between the constructor and the next demand. The second case is covered too: agreement on the constructor alone, with the other four, decides it.

**A repeated demand can always be deleted** (`asked_again`), and the full observation of the longer client is computed from that of the shorter one: bits, events with their places, alternatives left, and the place where it waits.

| Grammar of clients | Basis for a pair of bits | Both directions |
| --- | --- | --- |
| Every program of step C6 around `let x := □` or `let code x := □` | four tests | REP5, `bits_iff` |
| **The same with `match e with \| (_, _) => t`, everywhere in the client and in the programs compared** | the four and the constructor alone | proved, `five_iff` |
| The same at any type of nested pairs | one test for each sequence of positions without repetitions (`stests_iff`); the outer constructor only alone (`pair_tests_iff`) | proved |

**Axioms.** `propext` and `Quot.sound`, pinned for the headline theorems.

## 2. The client operation

`STm` is the language of step C6 with one more construct, `seen e`, which is `match e with | (_, _) => false`. The operation that the brief asks for is defined from it:

```text
andThen e t  :=  if seen e then t else t        -- match e with | (_, _) => t
```

Both branches are `t`, and `seen e` returns `false`. It has a typed result of any type. Its equations hold in every state, for every environment (`Cleap/Bridge/REP9Source.lean`):

| Question | Equation |
| --- | --- |
| Waiting | it waits where the pair waits, and `t` doesn't run (`andThen_need`) |
| Success, order of events, alternatives | `t` runs in the state that the pair leaves: its events come after the pair's and it takes the alternatives left (`andThen_ok`) |
| Memoised demand | the first demand of a shared pair is kept in its cell (`force_kept`); after that the test returns in the same state (`seen_known`) and `t` runs at once (`andThen_known`) |
| The two fields | they stay cells of the state, and nothing touches them (`seval_andThen`) |
| A constant instead | demands nothing and leaves the state (`seval_const`), so it agrees for all programs (`constant_blind`) |

The equations name levels of fuel. A run takes its fuel from the program's own bound, no run is stuck (`srun_not_stuck`), and more fuel changes nothing (`srun_eq`).

**Old programs run as before.** `up` puts a program of step C6 into the new language. Its evaluator gives the same value, events, places, alternatives and waiting place (`run_up`, `outcome_up`), so agreement of old programs is the old notion (`agree_up`).

## 3. The simulation

**The new language runs inside the old one.** `mark` puts a bit in front of each pair: `(e₁, e₂)` becomes `(false, (e₁, e₂))`, at every type. Then `seen e` is a projection to that bit, which C6 has. `mark_sim` proves that the two evaluators go step by step, and `run_mark` gives the outcomes:

```text
run_mark : outcome (run (mark e) ks) = the outcome of (srun e ks), with its value marked
```

So values, events, places, alternatives left and the waiting place are the same at every list. `agree_mark` follows: two programs of the new language agree iff their marked programs do.

This is not a definition of `seen` in C6. REP5 proves that there is none (`seen_not_definable`). `mark` changes the program that is observed as well as the client.

## 4. The theorem

```text
five_iff : (e and e' agree; .1; .2; seen; let p := □; (p.2, p.1))
  ↔ (∀ t, SAgree (let x := e; t) (let x := e'; t)) ∧ (∀ t, SAgree (let code x := e; t) (let code x := e'; t))
```

`e`, `e'` and `t` range over all programs of the extended language. `t` has any type, and its own choices, bindings and conditions.

**Why it is true.**

1. Marked programs are programs of C6, and a marked client is a client of C6. So REP5's theorem gives one test for each sequence of **bits of the marked type**. These bits are the positions of the original type: its bits and its constructors (`Pos`). Each such test is a program of the extended language (`stup`), so nothing is asked of a program that wasn't written (`tested_mark`, `sclients_iff`).
2. A bit inside a marked pair can be reached only through that pair's constructor. So once another demand has been made, the outer constructor is known. If it comes first, the next demand would have made the same choices for it (`demands_outer_first`, `demands_fields`). That leaves the constructor alone and the sequences of bits: 1 + 4 tests instead of 15.
3. The first bit and then the second is what returning the whole pair demands (`agree_whole`).

**Converse of step 1.** A client that asks for positions in an order is in the grammar, so necessity needs no extra client.

## 5. None of the five can be left out

`Cleap/Tests/REP9Independent.lean`. In each row the two programs agree in the other four tests.

| Only this test tells | Two programs | Theorem |
| --- | --- | --- |
| **the constructor alone** | `let x := coin; (x, x)` and `(false, false) <\|> (true, true)` | `needs_seen` |
| `p.1` | `let x := zz; (x, x)` and `(false, zz)`, with `zz := false <\|> false` | `needs_fst` |
| `p.2` | `let x := zz; (x, x)` and `(zz, false)` | `needs_snd` |
| the whole pair | `(drop x, x then y)` and `(drop x, y then x)` | `needs_whole` |
| the second bit first | `(x then y, drop x)` and `(y then x, drop x)` | `needs_backward` |

In the last two rows `x` and `y` are two shared coins at one place. All ten are programs of step C6. **So REP5's basis fails as soon as the client can demand the constructor** (`four_fail`), also when the client runs the program at each use (`four_fail_rerun`). The restricted theorem in both directions is REP5's `bits_iff`, for clients without that demand.

**A prefix isn't what is left of a completed run** (`prefix_lost`). The two diagonal programs have equal completed runs, at every list, with equal events. After the prefix that ends at the constructor, the first has made no choice and the second has made one, or waits for it. Nothing in the completed runs says at which point the event happened.

**What a client can make of it** (`onwards_tells`). A client that demands the constructor, then makes a choice of its own, and then reads the first bit, sees the order of the two events. At the list `false, true` it returns `true` for the first program and `false` for the second. Without the constructor the same client can't tell them apart.

## 6. The sequences

`Cleap/Tests/REP9Sequences.lean` computes, for all fifteen sequences without repetitions, which tell two programs apart. `c` is the constructor. A sequence stops where it ends, so every prefix is a row of its own.

| Two programs | Sequences that tell | Theorem |
| --- | --- | --- |
| the diagonal | `c` | `seq_diagonal` |
| only `p.1` | `1`, and `c` before or after it | `seq_fst` |
| only `p.2` | `2`, and `c` before or after it | `seq_snd` |
| only the whole pair | `1 2`, and `c` before, between or after | `seq_whole` |
| only the second bit first | `2 1`, and `c` before, between or after | `seq_backward` |
| one shared coin, two coins at one place | both orders, with `c` anywhere | `seq_shared` |
| the pair of the fourth row, its coins at two places | every sequence that has `2` | `unique_whole` |

* **Repeated demands.** `c 2 2 c 1` is computed, and derived from `c 2 c 1` by the theorem.
* **A continuation that branches on a bit** (`branching_runs`): it demands the constructor and the first bit, and asks for the second only if the first is `true`. It stops, waits or goes on by what it has read. `nested_same` applies the theorem to two different terms, and so covers this client with all others.
* **Programs that use the test themselves** are covered as well (`tested_both`).
* **Unique places.** With one place for two coins, only the whole pair tells the programs of the fourth row apart. With a place for each, the second field alone does, since its first event names the coin.

## 7. The search for counterexamples

`lake env lean --run scripts/rep9/enumerate.lean`, 95 s. It imports the extended language only, not the proof. For each program it computes the tree of its runs under the five tests. Programs with five equal trees are then compared under five more clients: the constructor before, between and after bits, repeated demands, a branch on a bit, a choice of the client's own after the constructor, and two interleaved runs of the pair.

| Sample | Programs | Classes under the five tests | Compared with further clients | Counterexamples |
| --- | --- | --- | --- | --- |
| All programs of step C6 for a pair of bits up to 9 nodes, one place | 45,942 | 596 | 45,346 | 0 |
| The same with `seen`, up to 8 nodes | 10,257 | 177 | 10,080 | 0 |
| Two shared coins at one place, fields up to 4 nodes | 4,624 | 200 | 4,424 | 0 |
| The same with two places | 4,624 | 400 | 4,224 | 0 |

On the first sample REP5's four tests made 571 classes, so the constructor alone splits 25 more.

**Criterion for a smallest witness.** Programs are ordered by nodes, and then by the order of the constructors in the script. The witness for a test is the first program for which an earlier one agrees in the other four tests and differs in this one. So the larger of the two programs is as small as possible, within the sample.

| Test | Smallest witness | Nodes |
| --- | --- | --- |
| the constructor alone | `let x := coin; (x, x)` and `(false, false) <\|> (true, true)`: the diagonal itself | 5 and 7 |
| `p.1` | `(false, coin)` and `let x := coin; (if x then false else false, x)` | 3 and 8 |
| `p.2` | the mirror image | 3 and 8 |
| the whole pair, the second bit first | none up to 9 nodes; within the two-coin sample at one place | 13 and 13 each |

`p.1` had a smaller witness in REP5 (6 and 7 nodes). It isn't one here, because the constructor alone tells those two programs apart. With two places, neither the whole pair nor the reverse order was ever needed. That is a measurement on 4,624 programs and not a theorem.

## 8. For clients, and what isn't proved

**Recommended.** To replace a pair of bits under clients that may match on its constructor, compare the five tests. If no client drops both fields of a match, REP5's four are enough.

* **A fresh invocation.** Proved here for a program that is named and run at each use, `let code x := e`, with clients of the extended language. Not proved: that putting `e` itself in the place of `x`, under other bindings, runs the same.
* **Nested products.** `stests_iff` holds at every type of nested pairs, and `pair_tests_iff` deletes the outer constructor. For a bit beside a pair, 65 of 325 sequences remain (`nested_number`). An inner constructor should be deletable in the same way when a position inside it is asked for as well. That isn't proved, and no smallest list is claimed.
* **Generated programs.** Nothing here is about them. `Follows` (REP1, REP2) compares a whole result with its source. A generated `match` that drops both fields needs its own comparison, for example through REP3's `Exposes`.
* **Not covered**: unknowns, recursion, failure, types with several constructors. The theorem says nothing about search order or node budget.

**Differences from the brief.** The brief asks for pairs of bits shared once at the outer binding. The theorem also covers nested pairs, repeated runs, and compared programs that use the new operation. The operation is defined from `seen` rather than built in, so the evaluator gains one case and not two.

**Failed approach.** Before the marked programs, the plan was to repeat REP5's induction for a type with constructors as positions. It needs a second reading of the translation. The marked type has it already.

## 9. Acceptance

| Item | Declaration or test | Trusted besides the kernel |
| --- | --- | --- |
| 1. The operation, its equations | `STm.andThen` and the equations of section 2; `constant_blind` | the evaluator `seval` as the meaning of `seen` |
| 1. Conservativity | `run_up`, `outcome_up`, `agree_up` | C6's evaluator |
| 1. Simulation | `mark_sim`, `run_mark`, `agree_mark` | nothing more: `mark` doesn't occur in `five_iff` |
| 2. The finite family, deletion, prefixes | `sequences` and the rows of section 6; `asked_again`, `asked_known`; `prefix_lost` | the places written in the examples |
| 3. Both directions, necessity | `five_iff`, `stests_iff`; the `needs_` theorems, `four_fail` | `soutcome` as what a client may see |
| 3. Unique places, bounds | `unique_whole`; section 7 | the script, for the measurements |
| 4. What remains | section 8 | |

## 10. Commands and outcomes

Lean 4.36.0, four cores, 24 December, on `c524fd6` plus this step.

| Command | Outcome |
| --- | --- |
| `LEAN_ABORT_ON_PANIC=1 lake build --wfail` | passed, 1926 jobs, no warning |
| `lake build --no-build --wfail` | passed |
| `lake test` | passed: 38,977 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage` | passed: 37,527 pairs in 797 modules, 613 pin files agree. This step adds none |
| `lake exe inventory` | passed: 858 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed (11, 10 and 7 files) |
| `lake env lean --run scripts/rep9/enumerate.lean` | exit 0, section 7 |

Left to CI: the self-tests of the integration scripts and `mypy`. This step doesn't change those scripts.
