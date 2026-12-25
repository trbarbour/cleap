# Report: step REP21 (a piece run at each use, in a fixed environment)

25 December 2026 · Claude for Timothy Barbour · Brief [REP21](../TASK-LEAN-AFTER-526.md) · Base `501e6fa6` (`main` with REP18, PR 543) · Lean 4.36.0 · New modules `Cleap/Bridge/REP21Move.lean`, `REP21Code.lean` · Tests `Cleap/Tests/REP21Calls.lean` · Trace [REP21](../trace/REP21.md)

## 1. Answer

REP18 left one case open. A closed program `d` is fixed and gives the shared bit `x` its value. A piece `e` with `x` free is **run at each use**: `let x := d; let code y := e; t`. Do the three tests that decide the clients sharing the result (`y`, `(x, y)`, `(y, x)`) decide these clients too?

**Yes, for any number of calls.** There is no separating client.

```text
fixed_bits_all : e and e' agree in the three tests, in the environment d
  ↔ ∀ t, Agree (let x := d; let code y := e; t) (let x := d; let code y := e'; t)
```

* `t` is any client of C6's language: it may run the piece any number of times, share some results, and ask for `x` before, between and after the runs.
* **Results of any type** are covered, with REP5's tests for the pair of `x` and the result (`fixed_all_iff`). `x` is a bit.
* In a fixed environment the clients that run the piece at each use tell **exactly the same pieces apart** as those that share the result (`shared_iff_code`).
* None of the three tests can be left out (`none_to_spare`).

What agrees is REP5's outcome: the value, the events in order with place and alternative, the alternatives left, or the place at which the run waits.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the four headline theorems.

## 2. Why it is true

The difficulty was that all runs share one `x`, so what one run does with it changes the next. The two programs may also bring `x` to its value at different moments.

1. **Between two demands `x` is untouched or known**, since it is a single bit. Nothing else about its history can matter to a later run.
2. **After a run, the two programs agree on which.** Suppose `x` is known in one and untouched in the other. The test `(y, x)` asks for it next. In the first program that takes no alternative, so in the second it takes none either. Then `d` makes no choice, and an untouched `x` is as good as known (`known_anyway`).
3. **If `x` is untouched**, the next run is the test `y`. **If it is known** with the value `v`, the next run is the test `(x, y)`, at some alternatives that give `v` (`Reach`).

The Lean proof puts beside each run a run of the closed pair `(x, y)` **with an `x` of its own**. REP5's theory says how two such pairs are related, whatever is asked of them and in whatever order. When another run has made the program's `x` known, the own `x` of this run **catches up** before it goes on, with alternatives that lead to the same bit, which need not be those that the program took (`Runs.ready`). So the environment's decisions are kept in the program, and only the private copy is fresh.

A run in the program and its counterpart in the pair are numbered differently. `tr_two` generalises REP5's `tr_sim` to one program numbered in two places, and `copy_move` says that a closed program is read alike wherever it is numbered.

## 3. Controls

`Cleap/Tests/REP21Calls.lean`; all claims are checked by the kernel.

| Question | Example | Result |
| --- | --- | --- |
| Two runs with reads of `x` between and after them | `woven`, on `xFirst` and `coinFirst` | value, events, alternatives left and waits written out |
| Is each test needed? | REP18's three couples, under a client that runs the piece twice and never asks for `x` | told apart, each couple (`none_to_spare`) |
| Do two runs replace a read of `x`? | `x` then a coin, both dropped; and the coin first | no: they agree when run twice, and `(y, x)` tells them apart (`twice_is_not_enough`) |
| Different histories of one bit | the same couple, with an environment that tosses a coin and is `true` either way | agree under **every** client, though the toss of `x` is the first event in one and the second in the other (`histories`) |
| `x` known in one program only | `if x then false else false` against `false`, for `x := true` or `x := false` | agree under every client (`untouched_is_known`) |
| A pair run at each use for the shared `x` | REP18's `pack_is_not_code` | differs: this is why the private `x` has to catch up |

`histories` says also what isn't observed. An event has a place, not an identity. The environment and the piece have the same place there, so the log can't say whose toss came first.

**No new search was run.** REP18's enumeration (`scripts/rep18/enumerate.lean`) compared 16,526 couples for bits and 5,030 for pairs of bits in fixed environments, under clients that run the piece at each use among others, and found no counterexample. The theorem explains that.

## 4. What is left

* **`x` of another type.** Point 1 fails for a pair: one of its bits may be known and the other not. I expect the theorem to hold, with the state of `x` given by the bits asked for so far: the tests ask for these in every order. This is a conjecture, not proved and not searched.
* **More than one free name.** Names that are bound independently of each other could be put into one pair, which leads back to the first point.
* **One environment for both pieces.** `code_fixed` has the same `d` on both sides. REP18's `fixed_iff` allows two.
* **Trust.** As in REP18: the theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6). Recursion, unknowns, failure and a demand for a constructor alone are outside of the language.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py`, `value_readers.py`, and the self-tests `scripts/test-checks.sh a`, `b` and `c`. Group `d` is left to CI. All proofs were built by Lake with the project's settings; a bare `lake env lean` was used only to print axioms.

```text
lake build Cleap.Tests.REP21Calls
```

**Shared files changed, all by additions:** `Audit/Library.lean` (two modules), one import each in `CleapTests.lean` and `Cleap/Bridge/E9Tests.lean`, and the generated lists `Audit/InventoryExamples.lean`, `Cleap/Bridge/AuditAllImports.lean`, `E3CompanyV5.lean` and `E3CompanyV7.lean`. No declaration is generated, so there are no pins. No production, CI, command or policy change.
