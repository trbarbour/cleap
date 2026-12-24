# Report: step REP5 (which observations suffice for a language of clients?)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-REP5.md`, with `doc/TASK-LEAN-AFTER-451.md` · Started from `e9da3fd` · New modules `Cleap/Bridge/REP5Walk.lean`, `REP5Client.lean`, `REP5Suffices.lean`, `REP5Consumer.lean`, `REP5Basis.lean` · Tests `Cleap/Tests/REP5Calibration.lean`, `REP5Independent.lean`, `REP5Regressions.lean` · Search `scripts/rep5/enumerate.lean` · Trace `doc/trace/REP5.md`

## 1. Answer

**For a pair of bits in the language of step C6, four tests decide every client.** If two closed programs agree on the whole pair, on `p.1`, on `p.2`, and when a client that shares the pair asks for **the second bit before the first**, then they agree under every client, however often and in whatever order it uses the pair (`bits_iff`). The converse is immediate, since the tests are clients.

**The first three don't suffice.** They decide every consumer that uses its value once (`client_bits`). They fail as soon as a client may share the value (`first_basis_fails`), or keep one run of it (`first_basis_fails_code`). None of the four tests can be left out.

**For any type the basis is one test for each order in which bits of the value can be asked for**, without repetitions (`tests_iff`). That is a finite list: 1 test for a bit, 4 for a pair of bits, 15 for a pair of a bit and a pair (`how_many`).

**The constructor test of REP3 isn't a program of this language.** `let x := coin; (x, x)` and `(false, false) <|> (true, true)` agree under every client of C6 (`diagonal_clients`). `match p with | (_, _) => false` tells them apart, so no C6 client can do what it does (`seen_not_definable`).

| Grammar of clients | Basis | Both directions |
| --- | --- | --- |
| One use: the hole, projections, truth tables after a bit, a constant that ignores the hole | the whole of what is at each position of the type; for two bits: whole, `p.1`, `p.2` | proved, `client_iff`, `client_bits` |
| The same with the constructor test | also the constructor at each position of a pair | proved, `client_iff`, `seen_bits` |
| **`let x := □; t`**, for every program `t` | one test for each order of bits; for two bits the four above | proved, `tests_iff`, `bits_iff` |
| **`let code x := □; t`**, which runs `□` at each use, for every program `t` | the same | proved, the same theorems |
| Shared or repeated use **and** the constructor test | not known | **the first extension without a theorem** |

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems. `client_iff` uses none.

## 2. What is observed, and what an agreement is

`outcome (run e ks)` is the observation of a closed program `e` at a list `ks` of alternatives. It is one of these:

* the value, the events in order, each with its place and alternative, and the alternatives left;
* the place at which the run waits, if the alternatives run out.

`Agree e e'` asks for equal outcomes at every list. Values, traces, counts and event lists follow (`Agree.valid`, `Agree.events`).

* **Partial decisions.** A run records only choices that were demanded. Nothing is said about a choice that wasn't, and no assignment is completed.
* **Identities are not observed.** Outcomes hold places, written in the source. The proof compares identities of the two programs only through their places, so there is nothing to rename.
* **Separate notions.** Agreement is about all runs of the source. It gives no equal node budget, no level at which a search finds the answers, and no order of answers.
* **Finite check.** `agree_of_bound` derives agreement at all lists from those up to a length at which every run ends. The witnesses here are checked so, by the kernel.

## 3. The theorem for shared and repeated use

```text
tested_iff : (e and e' agree under tup l ls, for all sequences l :: ls without repetitions)
  ↔ (∀ t, Agree (let x := e; t) (let x := e'; t)) ∧ (∀ t, Agree (let code x := e; t) (let code x := e'; t))
```

`tup l ls` is a program of C6 which shares its value and returns the listed bits in the listed order. Both contexts have **a single syntactic hole**. In the first the hole's computation is shared by all uses of `x`. In the second each use runs it afresh. `t` ranges over every program of the language: its own choices, bindings, conditions and named code included.

**Why it is true.** No client can do more with a value than demand its bits, one after another.

1. **The client's own choices.** Both runs meet the same ones, at the same places. They are apart from the hole's: a program numbers its choices from its own supply, and each run of the hole has a supply of its own (`fits_of_placed`, `Frame`).
2. **Induction over the client** (`tr_sim`): the two translations of `t` stay in step if each demand of one bit from the hole does.
3. **A demand of one bit.** What the maps say about one run of the hole is the result of a sequence of demands (`Met.seen`). If the next bit is new, the test for the longer sequence says that both runs go on alike. If it was asked for before, it is known, and both have it for nothing. So no test needs a repetition.
4. **Several runs** don't disturb each other, since a program reads and writes only its own region (`tr_local`).
5. **From readings to runs**: C6's theorem that the evaluator and the reading of the translation go step by step (`run_shared`, `outcome_iff`).

This is a **separation and closure argument**, not an instance of the Yoneda lemma. The tests are a few programs of the language, and none of them returns the raw representation of its hole. Consumers are covariant in the value: `k.comp j` is `k` after `j` (`Client.plug_comp`). Observations go the other way, from a client `t` to the outcome of `t` around `e`.

## 4. The first grammar, and the constructor test

`Client S a b` has one hole of type `a` and a result of type `b`. The flag `S` says whether `seen`, the constructor test, belongs to the grammar.

* **Tied to C6.** Without `seen` a consumer is a C6 program (`Client.plug`). `run_plug` proves that its run does what the grammar's own semantics says, at every level. `agree_shared` shows that these are the clients that use a shared value at most once.
* **The basis is stated apart** (`Basis`, over the positions `Spot`). Sufficiency is by induction on the consumer. The step that matters: a consumer that returns a pair is a chain of projections (`Client.spot`).
* **Two constants.** `const` ignores the hole and demands nothing. A constant truth table demands its bit, so it shows the choice in it. They are two consumers (`constants`). No postprocessor is assumed strict without saying so: a truth table is strict because C6 writes it as an `if`.
* **`diagonal_agrees` and `diagonal_seen` replayed.** Without `seen` the two programs agree for the whole grammar, with it they don't (`diagonal_grammars`).

`exposes_iff` of REP3 compares a generated pair with a reference pair at one map. It isn't used: these theorems compare two source programs at every reached map, and prove that passage themselves.

## 5. None of the four tests can be left out

| Only this test tells | Two programs | Theorem |
| --- | --- | --- |
| `p.1` | `let x := zz; (x, x)` and `(false, zz)`, with `zz := false <\|> false` | `needs_fst` |
| `p.2` | `let x := zz; (x, x)` and `(zz, false)` | `needs_snd` |
| the whole pair | `(drop x, x then y)` and `(drop x, y then x)` | `needs_whole` |
| the second bit first | `(x then y, drop x)` and `(y then x, drop x)` | `needs_backward` |

In the last two rows `x` and `y` are two shared coins **at one place**. `drop x` demands `x` and returns `false`. `u then v` demands both and returns `v`.

**What the fourth test sees.** Alone, `x then y` and `y then x` look the same: two events at one place, and the second coin's value. After `drop x`, the coin `x` is known, so the first returns the coin that is still open and the second returns the known one. The needed observation is therefore the **joint state after a first demand**, reached through the second field. A single projection, or the whole pair from left to right, never reaches it.

**Places matter here.** In the search below, whenever a place names one coin only, the whole pair and the reverse order never told anything that the other tests didn't. That is a measurement on 4,624 programs and not a theorem.

**Against CA9C.** There the ways to compute a pair are the compatible pairs of ways to compute its sides. That result knows which choice each side decided. Here a client sees only places, and two coins may have the same place, so agreement of both projections doesn't determine the pair. The two results agree where a place names one choice, as far as the sample shows.

## 6. Which observation tells which regression

Computed in `Cleap/Tests/REP5Regressions.lean`. Each entry is the **weakest** observation that tells the two programs apart: their set of values; the number of ways to each value; the lists of alternatives with their values; the events with their places.

| Regression | Whole result | `p.1` | `p.2` | Second bit first |
| --- | --- | --- | --- | --- |
| REP3's `A` and `B` (`row_AB`) | same | same | **number** | same |
| One shared coin, two coins at one place (`row_shared`) | **values** | same | same | **values** |
| One value, two equal alternatives in the first field (`row_equal`) | **number** | **number** | same | **number** |
| C6's two compensating errors (`row_mutant`) | **places** | **number** | **number** | not computed |
| REP1's exchanged places (`row_exchanged`) | **places** | **places** | **places** | **places** |
| The order of two demands (`row_order`) | same | same | same | **lists** |
| The diagonal pairs (`diagonal_clients`, `diagonal_seen_differs`) | same | same | same | same; only `seen` tells |

* **Exchanged places** are told by places in every test, and by nothing weaker in any of the four.
* **Failure first against slow choice first** is outside the grammar: C6 has no failure and no unknowns. In target terms (`cut_flag`), a search at level zero returns no answer in both cases, and only the flag `narrowingCut` tells that one of them was cut. With one node it is `budgetCut` (`budget_flag`). So a client that concludes something from an empty answer needs the flags.

## 7. The search for counterexamples

`lake env lean --run scripts/rep5/enumerate.lean`, 59 s. It imports the source language only. The order is by size, then by the order of constructors in the script. A smallest witness is one whose later program comes first.

| Sample | Programs | Classes under the four tests | Compared with three further clients | Counterexamples |
| --- | --- | --- | --- | --- |
| All programs for a pair of bits up to 9 nodes, one place | 45,942 | 571 | 45,371 | 0 |
| Two shared coins at one place, fields up to 4 nodes | 4,624 | 200 | 4,424 | 0 |
| The same with two places | 4,624 | 400 | 4,224 | 0 |

The three clients ask a shared pair twice, or run the program twice and interleave the demands.

**Smallest witnesses.** For `p.1`: `(false, if coin then false else false)`, 6 nodes, and `(false, false) <|> (false, false)`, 7 nodes. For `p.2` the mirror image. For the whole pair and for the reverse order there is none up to 9 nodes. The smallest among the two-coin programs have 13 nodes each. A smaller pair between 10 and 12 nodes outside that family isn't excluded.

## 8. Calibration (REP5.1)

`Cleap/Tests/REP5Calibration.lean` proves the example of `doc/NOTE-YONEDA.md`, section 4, with no axioms.

| Question | Answer |
| --- | --- |
| Inputs | any function `f : Side → Code`, with no inverse assumed |
| Legal substitutions | any type of results and any two results |
| Observation, reconstruction | the result; a code eliminated with its own two values gives itself back (`pickCode_rebuilds`) |
| Result | `f` preserves all observations iff it is the intended conversion at each point (`keeps_iff`) |
| Where the generic observation is needed | only from left to right, at the result type `Code`. Any two different labels do (`keeps_of_labels`), and equal labels test nothing (`equal_labels`) |
| The crossed function | has an inverse and commutes with every function after the result, and fails (`crossed_inverse`, `natural`, `crossed_fails`) |

## 9. For clients, and what isn't proved

**Recommended.** To replace a pair of bits under clients that may share it, compare the four tests, with values, events and places. For a client that uses the value once, the whole result or its one projection is enough. Add the constructor test only for clients that match on the constructor and drop both fields.

**Not proved.**

* **The constructor test together with sharing.** The natural candidate has sequences that may also stop at a constructor. C6 has no program for it, so this needs an extension of the language, its evaluator and `eval_sim`.
* **A program put in place under other bindings.** The contexts here name the hole first. That `let code x := e; C[x]` runs as `C[e]` isn't proved.
* Recursion, unknowns, failure, constraints, types with several constructors, and generated programs. For the last, `Follows` (REP1, REP2) gives the passage for a whole result only.
* That the first basis suffices whenever a place names one choice (section 5).

This is no claim of full abstraction for CLeaP or Lean.

**Failed approach.** Whole result and both projections as the basis for shared use. Two programs with the reverse order refuted it before the proof was written; `needs_backward` is the smaller form that the search gave.

## 10. Trusted inputs

The evaluator of `Cleap/Source/Trace.lean` as the meaning of the language, and `outcome` as what a client may see; the places written in the examples; the kernel. The translation isn't trusted: it occurs in the proof and not in the statements of `tested_iff`, `tests_iff` and `bits_iff`. It does occur in the meaning of `seen`, which C6 can't express.

## 11. Commands and outcomes

Lean 4.36.0, four cores, 24 December, on `e9da3fd` plus this step.

| Command | Outcome |
| --- | --- |
| `LEAN_ABORT_ON_PANIC=1 lake build --wfail` | passed, 1864 jobs, no warning |
| `lake build --no-build --wfail` | passed |
| `lake test` | passed: 37,392 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage` | passed: 36,416 pairs in 766 modules, 596 pin files agree. This step adds none |
| `lake exe inventory` | passed: 827 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed (11, 10 and 7 files) |
| `lake env lean --run scripts/rep5/enumerate.lean` | exit 0, section 7 |

Left to CI: the self-tests of the integration scripts and `mypy`. This step doesn't change those scripts.
