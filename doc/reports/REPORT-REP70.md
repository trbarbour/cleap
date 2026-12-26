# Report: step REP70 (two fields, two environments: which tests decide)

26 December 2026 · Claude for Timothy Barbour · Brief REP70 of the work packages after #811 (`TASK-LEAN-AFTER-811.md`, #867) · Base `dcb1d358` (`main` with #868, which has #851, step REP60) · Lean 4.36.0 · New modules `Cleap/Bridge/REP70Count.lean`, `REP70Order.lean`, `REP70Few.lean` · Tests `Cleap/Tests/REP70Two.lean`, `REP70Reruns.lean` · Trace [REP70](../trace/REP70.md)

## 1. Answer

**Ten tests decide, and no fewer do** (`least_ten`). A program is an environment `x` of two bits and a piece that gives a bit `y` and may read `x`. Two programs are compared, each with an environment of its own. *Decide* means: if they agree in these tests, they agree for every client, whether it shares the result or runs the piece at each use.

**The candidates** are the 15 orders in which a client can ask for some of `x₁`, `x₂` and the shared `y`, each at most once. Below, `12y` stands for `x₁`, then `x₂`, then `y`. The minimality is about these 15. Section 5 looks at 34 tests that also run the piece twice.

**A set of them decides exactly if it has all of one of six sets** (`minimal`). Each has seven fixed tests, one of two pairs, and one of three endings:

| Part | Tests |
| --- | --- |
| always | `1`, `2`, `y`, `1y`, `1y2`, `2y`, `2y1` |
| one of | `12` with `21y`; or `21` with `12y` |
| one of | `y12`; or `y21`; or `y1` with `y2` |

So four of the six have ten tests and two have eleven (`sizes`).

**Fewer orders of the environments alone.** Step REP60 asks for all four, `1`, `2`, `12` and `21`, beside the seven tests for a common environment: eleven. **One of `12` and `21` can go**, if the other order is asked for with `y` after it. This holds for any number of fields, in any nesting (`order_from_result`, `fewer_envs`). `1` and `2` can't go.

**Trading for runs of the piece.** With two runs as further tests, at least nine are needed (`least_nine`). Whether nine are enough is open.

**Axioms.** `propext` and `Quot.sound` at most, pinned for six theorems.

## 2. How the environments are transported

As in step REP60, an environment is put in the place of the other. A program is a client of its environment. If no client tells the environments apart, the second piece moves to the first environment, and a family for a common environment serves (`common_shared`). So the first question is which orders of the fields show that the environments agree. By step REP5 all four orders do, and without a piece none can be left out. With the tests of the piece at hand, three do.

## 3. Why one order of all fields is enough

**Claim** (`order_from_result`, any type of environment). Let `g` and `h` be two orders of all fields. If the environments agree in the order `g`, and the programs agree in the order `h` and then `y`, then the environments agree in the order `h`.

The danger is that in the order `h` the fields end earlier in one program, and its piece makes up for it. The proof counts runs.

1. After all fields, what the piece does depends on their values alone (`stage`, `piece_same`). Say it has `T(v)` runs left in the first program after the values `v`, and `T'(v)` in the second.
2. The number of runs of the fields that end with `v` doesn't depend on the order in which they are asked for (`ends_order`). So by `g` it is the same number, `N(v)`, in both programs, also in the order `h`.
3. The whole runs with `v` are equally many in both. So `N(v)·T(v) = N(v)·T'(v)`, and `T(v) = T'(v)` where `N(v)` isn't zero.
4. Suppose that the fields have ended with `v` in the first program, and the second still waits. All its runs from here end with `v`, and there are `k ≥ 2` of them. So what is left are `T(v)` runs in the first program, and `k·T'(v)` in the second. The tests say that these numbers are equal. That contradicts (3) (`not_late`).

Step REP32 compared averages of lengths. Here it matters which values a run ends with, and a count for each value is simpler than an average for each value.

**The hypothesis on `h` is needed**: it has to ask for *all* fields. The pair `apart_b` of section 4 agrees in `12` and in `2y`, and differs in `2`.

## 4. Why no other set decides

For each of 13 groups of tests there are two programs that these tests, and no others of the 15, tell apart (`apart`). So a set that decides has a test of each group, and that is enough (`which`).

| Told apart only by | The programs | Theorem |
| --- | --- | --- |
| `1` | `x₁` is `true`, or waits for the coin of `x₂`; the piece asks for `x₂` | `apart_a` |
| `2` | the mirror image | `apart_b` |
| `12`, `21` | both fields wait for one coin, or each for its own; the piece makes up for it | `apart_joint` |
| `21`, `21y` | if `x₂` has been asked for, `x₁` shows the first or the second of two coins | `apart_ba` |
| `12`, `12y` | the mirror image | `apart_ab` |
| `y`; `1y`; `2y`; `1y2`; `2y1` (five groups) | the pairs of step REP27, in a common environment | `apart_y`, `apart_ay`, `apart_by`, `apart_ayb`, `apart_bya` |
| `12y`, `21y` | step REP27 | `apart_aby` |
| `y1`, `y12`, `y21` | step REP27 | `apart_ya` |
| `y2`, `y12`, `y21` | step REP27 | `apart_yb` |

The examples that the brief asks for:

* **Equal in all marginals, different jointly:** `apart_joint`. Each bit alone agrees, and so does every test with `y`. Only the two fields together differ.
* **Swapped demand order:** `swapped`. `12` agrees and `21` doesn't.
* **A client that ignores a field:** `ignoring`. All tests without `x₂` agree, and a client that asks for `x₂` alone sees one toss, or none.
* **Two tosses:** `two_tosses`, step REP60's example with a second field that isn't used. `1`, `y`, `12`, `21`, `2y` and `y2` see it, and the tests with both `x₁` and `y` don't.

**A broken control:** the ten tests without `1` don't decide.

## 5. Runs of the piece in place of other tests

The candidates are now 34: the orders of some of `x₁`, `x₂` and at most two runs. A set decides here if agreement in it gives agreement in all 34, which is less than agreement for all clients. So the bound below is the stronger for it.

* **No fewer than nine decide** (`least_nine`). Six groups and the group of `y` have no test in common, which makes seven. Three more groups share tests, but no test is in all three, so they need two.
* **`1` and `2` stay** (`environments_stay`). No run of the piece stands in for them.
* **What runs could save.** Two runs `yy` tell apart what `y` does, and also what `1y` or `2y` does in step REP27's pairs. So `yy` might take the place of two tests. The set `1, 2, 12, 21y, 1y, 1y2, 2y1, y12, yy` has a test of every group known here (`nine`, and the script for all 14 pairs).
* **First obstruction.** To show that these nine decide, one has to derive `y` and `2y` in a common environment from the others. In `2y` the piece starts with `x₂` alone known. A second run starts there only if the first run asked for `x₂` and not for `x₁`. Otherwise `2y` has to follow from the tests by a count that covers several states of the environment at once, and I have no proof of that. A search over 6,108 pieces in each of eight environments found no counterexample, and it does find one if `y` takes the place of `yy`.

## 6. A second reading

`scripts/rep70/two.py` shares no code with Lean. It checks the pairs, and that they give ten of 15 and nine of 34. It tries the six sets on 21,000 programs with 840 environments, and finds no two programs that one of them misses. If `1` is left out, it does. The search also led to the claim of section 3 before there was a proof. It is finite and proves nothing for all programs.

## 7. Recommendation

* **For two fields and two environments use `1`, `2`, `12`, `y`, `1y`, `1y2`, `2y`, `2y1`, `21y` and `y12`.**
* For more fields, use `fewer_envs` with a family of steps REP46 to REP53: one order of all fields may be left out of the tests of the environments.
* No change to a procedure, command or default is proposed.

## 8. What is left

* **Nine tests** with two runs (section 5).
* **More fields:** the upper bound is the family for a common environment, and the orders of the environment but one. Whether that is the least number isn't shown.
* **Clients that choose** what to ask by what they have seen can do the work of several orders. They aren't among the candidates.
* **Trust.** As in steps REP18 to REP60: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 9. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI. The bridge modules build in about a second each, the tests in ten and eight, and the script takes about 45 seconds.

```text
lake build Cleap.Tests.REP70Two Cleap.Tests.REP70Reruns
python3 scripts/rep70/two.py
```

**Shared files changed:** none. The five modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
