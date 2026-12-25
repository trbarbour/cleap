# Report: step REP18 (what must be observed of a piece with one free shared bit?)

24 December 2026 · Claude for Timothy Barbour · Brief [REP18](../TASK-LEAN-PARALLEL-501.md) · Baseline and worktree base `fc304421` · Lean 4.36.0 · New modules `Cleap/Bridge/REP18Pack.lean`, `REP18Fresh.lean`, `REP18Envs.lean` · Tests `Cleap/Tests/REP18Open.lean` · Search `scripts/rep18/enumerate.lean` · Trace [REP18](../trace/REP18.md)

## 1. Answer

The question is about two pieces `e` and `e'` with one free shared bit `x`, in the language of step C6. A closed program `d` gives `x` its value: `let x := d; let y := e; t`.

**It depends on whether `d` is fixed.**

* **For all environments no extra observation is needed, only the right environment.** Let `x` be `false <|> true` at a place that neither piece has. If the pieces agree there under the tests of step REP5, which look at the result only, they agree **in every closed environment and under every client**. The client may ask for `x` before or after the piece, share the result, or run the piece at each use (`every_environment`). For a piece that gives a bit this is **one test** (`one_test`).
* **For one fixed environment the client must also ask for `x`**, at any point among the bits of the result. For a piece that gives a bit there are three tests: `y`, `(x, y)` and `(y, x)`. They decide every client that shares the result (`fixed_bits_iff`), and none can be left out (`needs_y`, `needs_xy`, `needs_yx`).

| Claim | Environment | Clients | Tests for a bit | Status |
| --- | --- | --- | --- | --- |
| `one_test`, `every_environment` | every closed `d` | all, result shared **or** piece run at each use | 1 (`x` a coin at its own place) | proved, both directions |
| `fixed_bits_iff`, `fixed_iff` | one fixed `d` | all, result shared | 3 | proved, both directions |
| The same tests, piece run at each use | one fixed `d` | a few | 3 | **not proved**; no counterexample in the sample (section 6) |

**Axioms.** `propext` and `Quot.sound` at most, pinned for the five headline theorems.

## 2. `x`, or a fresh coin at the same place

The first piece returns `x`, the second returns `false <|> true` at place 1. The environment is also `false <|> true` at place 1.

| Observation | `x` | fresh coin | Theorem |
| --- | --- | --- | --- |
| the result alone | one choice at place 1 | the same | `alone`: they agree |
| `(x, y)`, on the list `[false]` | `(false, false)`, done | waits at place 1 | `with_x`: they differ |
| `(y, x)`, on `[false]` | `(false, false)`, done | waits at place 1 | `with_x_after`: they differ |
| the piece run twice, `x` not asked for | both runs read one bit | two coins | `two_calls`: they differ |
| the result alone, with `x` a coin at place 9 | waits at 9 | waits at 1 | `own_coin`: they differ |

What is observed is that of step REP5 (`outcome`): the value, the events with place and alternative, and the alternatives left; or the place at which the run waits. Alone, the log can't say whose choice was met, since the environment and the piece use the same label. Asking for `x` as well shows it, and so does a label that only the environment has.

**The allowed environments** are the closed programs of type bit: `d : Tm [] .bit`. The binding is just outside the piece and stays there. `d` has no names, so an environment that shares more with the client than `x` is not covered.

## 3. A fixed environment: `x` and the result as one shared pair

`pack d e` is the closed program `let x := d; let y := e; (x, y)`.

**The encoding is exact when the pair is shared** (`opened_agree`, `packed_agree`). A client `t` of `x` and `y` becomes the client `let x := p.1; let y := p.2; t` of the pair, and a client `t` of the pair becomes `let p := (x, y); t`. In both cases the two programs have the **same target program**, number for number, and the same places. So sharing, scope and labels are kept. The grammar isn't restricted: `t` is any program of the language, of any type, and `d` may have any type here. The one lemma on terms is that names added outside change nothing (`tr_wk`, `place_wk`). It is proved here. No substitution theorem is used.

So step REP5's theorem applies to the pair, and gives the tests: one for each order of the bits of `x` and of the result, without repetitions (`fixed_iff`). For two bits those are four. The one that asks for `x` alone never runs the piece and is settled (`ignored`).

**Each of the three is needed.** Two pieces for each, which agree in the other two:

| Test | Pieces | `d` |
| --- | --- | --- |
| `y` | `if x then false else false`, and `false` | coin at 1 |
| `(y, x)` | whether `x` and a coin differ, asking for `x` first, and for the coin first | coin at 1 |
| `(x, y)` | `x`, then a coin that is the result, then a dropped coin; and a dropped coin, then the result, then `x` | a coin at 1 that is `true` either way |

**The encoding fails when the piece is run at each use** (`pack_is_not_code`). Each run of the pair makes a new `x`. With `e = x` and `d` a coin, two runs of the piece read one bit, and two runs of the pair toss two coins. So `let code p := pack d e` can't stand for `let x := d; let code y := e`.

## 4. All environments: a coin with a label of its own

Take a place `k` that is not in the text of either piece (`Tm.Avoids`, a Boolean check).

```text
every_environment : e and e' agree in the tests of REP5 with x := (false <|> true at k)
  ↔ (∀ d t, Agree (let x := d; let y := e; t)      (let x := d; let y := e'; t))
  ∧ (∀ d t, Agree (let x := d; let code y := e; t) (let x := d; let code y := e'; t))
```

**Why it is true.** A demand of the piece is a walk through choices. With the coin, the event at `k` marks the point at which the piece asks for `x`, and the two alternatives say what it does with each value.

1. The translation of the piece in the environment `d` and its translation with the coin go **step by step** (`tr_sub`). Where one meets the coin the other reads `d`. Elsewhere they meet the same choices.
2. By step REP5, the tests relate the two pieces with the coin, for any number of runs. Since `k` is nobody else's label, both ask for the coin at the same time, and so both read `d` at the same time, with the same result (`Setting.steps`).
3. In the environment all runs share one `x`. With the coin each run has its own. This is no difficulty: a run that meets its coin when `x` is known reads the value without a choice.
4. A client that shares the result is a client that runs the piece once (`shared_once`).

**The environment `d` itself may use the place `k`.** Only the pieces must avoid it.

**The premise is needed** (`place_must_be_own`). With `k = 1`, `x` and the coin at 1 agree, and they differ for `x := true`.

**For a pair of bits as the result, each of REP5's four tests is still needed.** The witnesses of REP5 are pieces that ignore `x` (`pair_needs`, `pair_needs_whole`).

## 5. One closure is not all closures

Agreement for a fixed `d`, under all clients, says less than agreement for all `d`:

* **Values aren't enough.** `if x then false else false` and `false` agree under every client for `x := true` and for `x := false` (`deterministic`). A coin tells them apart (`not_from_values`). In an environment without choices nobody sees that `x` was asked for.
* **An environment that waits isn't enough either.** `not x` and `if x then false else false` agree under every client when `x` is a coin that is `true` either way (`not_from_one`), and a coin with two values tells them apart.
* **A coin with two values isn't enough if its label is used by the piece and the client doesn't ask for `x`** (`alone`).

## 6. Bounded search

`scripts/rep18/enumerate.lean` imports the source language only. The sample is every piece up to 6 nodes, from both literals, `x`, a coin at place 1, `let`, `if` and pairs: 2,088 pieces that give a bit and 788 that give a pair of bits. There are eight environments: both values, coins at 1 and 2, a coin that is `true` either way, a negated coin, and two that toss two coins.

| | Comparisons | Counterexamples |
| --- | --- | --- |
| Fixed environment, bits: pieces equal in 3 tests, compared under 3 clients that share and 6 that run at each use | 16,526 | 0 |
| Fixed environment, pairs: equal in 14 tests, 2 clients that share and 4 that run at each use | 5,030 | 0 |
| All environments, bits: equal in the one test, compared under all these clients in all eight | 2,061 | 0 |
| All environments, pairs: equal in the four tests | 587 | 0 |

For the clients that run the piece at each use in a **fixed** environment this is the only evidence. For the others it is a check that doesn't rest on the proof. The run takes 4 min 48 s.

**What the sample doesn't show.** Up to 6 nodes only the test `y` is ever the only one that tells two pieces apart. The witnesses for `(x, y)` and `(y, x)` in section 3 are larger, and were found by hand. So a small sample would have suggested a smaller basis, wrongly.

## 7. Checks and reproduction

At this branch, all with success: `lake build --wfail` (1,976 jobs), `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py`, `value_readers.py`, and the self-tests `scripts/test-checks.sh a`, `b` and `c`. Group `d` is left to CI.

```text
lake build Cleap.Tests.REP18Open
lake env lean --run scripts/rep18/enumerate.lean        # 5 minutes; "4 4" as arguments: seconds
```

**Shared files changed, all by additions:** `Audit/Library.lean` (three modules), the generated lists `Audit/InventoryExamples.lean`, `Cleap/Bridge/AuditAllImports.lean`, `E3CompanyV5.lean` and `E3CompanyV7.lean`, one import each in `CleapTests.lean` and `Cleap/Bridge/E9Tests.lean`. No declaration is generated, so there are no pins. After the baseline, `main` took other steps. CI checks this branch merged with `main`.

## 8. What is left

* **A fixed environment with the piece run at each use**: the three tests are conjectured to suffice. The proof would need the runs' histories to share the environment's choices, with the same value reached in different ways.
* **More than one free name, or an `x` that is a pair.** Section 3 holds for `x` of any type. Section 4 is for a bit: a pair would need a coin for each of its bits, and bits that are asked for apart.
* **The environment inside the client**: an `x` that is bound by a program with names of its own, and a hole under further bindings. That is the question of arbitrary depth, which has another owner.
* **Trust.** The theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6).
* **Not covered**, as the brief asks: a demand for a constructor alone, recursion, unknowns, failure, generated programs.
