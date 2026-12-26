# Report: step REP46 (226 tests for five shared fields)

26 December 2026 · Claude for Timothy Barbour · Brief [REP46](../TASK-LEAN-AFTER-726.md) · Base `da85c381`, which is `cf83846a` and the briefs · Lean 4.36.0 · New modules `Cleap/Bridge/REP46Cover.lean`, `REP46Bound.lean` · Tests `Cleap/Tests/REP46Five.lean` · Trace [REP46](../trace/REP46.md)

## 1. Answer

**Yes, the 226 tests are enough.** The setting is that of REP29, REP32 and REP38. A closed program gives some bits, the *fields*, in any nesting. Two pieces with these fields free give a bit `y`, and a client shares both. An *order* `(g, y, t)` is a client that asks for the fields `g`, then `y`, then the fields `t`, its *tail*.

There are three separate results.

1. **The certificate** (`candidate_passes`). The candidate of the [review](../REVIEW-LEAN-AFTER-726.md) passes the review's condition for zero to five fields left. The kernel computes this. No program occurs in it.
2. **The theorem about clients** (`enough`, `candidate_iff`). A family of orders that meets the condition decides every client. So the candidate decides every client for up to five bits in any nesting.
3. **The restricted claim** (`least`, `candidate_least`). No family that meets the condition is smaller. **This doesn't say that 226 is the least number of tests.** A family may decide without meeting the condition, and nothing here excludes that.

| Fields | This family, and least for the condition | REP29 | Least within REP29's orders |
| --- | --- | --- | --- |
| 2 | 7 | 8 | 8 (REP27) |
| 3 | **18** | 26 | 23 (REP32) |
| 4 | **57** | 108 | 84 (REP38) |
| 5 | **226** | 552 | not known; REP38 has 397 that are enough |

The columns don't contradict each other. The new family has orders that ask for *every* field, which REP29 leaves out.

**Independence.** The proof uses REP29, REP32 and REP38. It doesn't import REP43, and I haven't read REP43's proof. Its table reached this step through the review, as data.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. Why the condition is enough

**The condition** (`Passes`). Fix the fields `g`. The empty tail is tested. For each target `t`, a tail of REP29, and each field `m` that is left:

* some tested tail becomes `t` without `m`, when `m` is left out of it too;
* if `t` has `m`, some tested tail has `m`.

**The argument** (`follows_sound`). REP38's `one_known` says that after `y` there are two cases. Either the environment is in one state in both programs, and no tail tells them apart. Or some field `m` is known in both. Then asking for `m` makes no choice, so it can be put into a tail or left out, and the comparison says the same (`Known.drop_iff`). So `t` says what the tested tail says.

**What the second half is for.** "Known in both" doesn't say that the *value* is the same in both. One tested tail with `m` shows that. If `m` is in neither tail, the value plays no part.

`m` depends on the run, so the condition asks for every `m`. No lemma was missing.

`enough` is stated for any list of orders. `family_meets` reduces a family given by patterns over numbered fields to one check for each number of fields left, so the kernel does six checks and not one for each of the 32 lists `g`.

## 3. Why no smaller family meets it

Fix `g`, with `k ≥ 2` fields left, and take one of them, `m`. Every tail over the other `k - 1` fields is a target. So it is a tested tail without `m`, and a tested tail gives only one such tail. The number of tested tails is at least the number of lists without repetitions over `k - 1` things, the empty one included: 2, 5, 16 and 65 for two to five fields left.

With one field left this argument gives 1, and the second half of the condition gives 2: the empty tail, and one with the field.

`least` adds these numbers over all `g`. It holds for any number of fields, and for a list of orders with repetitions.

```text
5 fields:  1 × 65 + 5 × 16 + 10 × 5 + 10 × 2 + 5 × 2 + 1 = 226
```

That the bound is reached is checked for up to five fields. Whether it is for six isn't asked here.

## 4. Controls

* **A tail left out** (`without_one`): without any one of its tails, for any number of fields left up to five, the candidate fails. This follows from the bound.
* **A tail written twice** (`written_twice`): in the place of another it fails, and beside all of them it does no harm.
* **The single field** (`single`): with one field left, the empty tail alone satisfies the first half of the condition. A check without the second half would accept it.
* **That mistake, with programs** (`single_needed`): the family for three fields without the three orders for the last field has 15 orders. Two pieces of REP29 agree in all 15, and a client tells them apart.
* **The orders with every field** (`full_needed`): 14 of the 18 orders for three fields are among REP29's 26. For two other pieces of REP29 only `(y, x₃, x₂, x₁)` of the 18 shows the difference, and it isn't among the 26. So the shorter family can't be had by choosing among REP29's orders.
* **Five fields, computed** (`swap_same`, `swap_differs`): asking for two fields that wait for one coin in either order is the same for every client, checked by the 226 orders. With two coins a client sees a difference.
* **Without Lean:** `scripts/rep46/tails.py` reads the table from the review and finds the same: all targets follow, also the tails with every field, and without any one tail some don't.

## 5. Cost in the kernel

One run on the machine of section 7, as `set_option profiler true` reports type checking.

| Check, for five fields left | Lists compared for each `m` | Time | Axioms |
| --- | --- | --- | --- |
| `passes`: every target | 206 | 4.2 s | `propext` |
| `covers`: every list over the other four fields | 65 | 1.7 s | `propext`, `Quot.sound` with `covers_passes` |

For three and four fields left `passes` takes 0.02 s and 0.17 s. So exhaustive reduction isn't costly here, and a certificate with more structure isn't needed. `covers` also covers the tails with every field. The test module builds in about 20 seconds.

## 6. Recommendation

* **For a proof by hand** that two pieces agree beside three, four or five shared fields, use `candidate_iff`: 18, 57 or 226 orders. `decides` computes them for given programs.
* **Keep the executable procedures as they are.** No command is proposed.
* **REP43 and this step agree**, by proofs with different authors. One of them is enough for later work. `enough` takes any family, so a better table needs only a new check.
* **REP47** may use `Meets`: it asks which parts of the condition a deciding family can't avoid.

**What is left.** Whether a family that doesn't meet the condition can decide with fewer orders; six fields; results of other types than a bit; clients that run the piece at each use. As in REP29, the theorems are about C6's source language and its translation.

## 7. Checks and reproduction

On base `da85c381`, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The first run refused two registrations and one library lemma that uses the axiom of choice (`List.length_erase_of_mem`). Both are repaired, and the numbers here are from the second run. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP46Five
python3 scripts/rep46/tails.py doc/REVIEW-LEAN-AFTER-726.md
python3 scripts/rep46/tails.py doc/REVIEW-LEAN-AFTER-726.md --lean    # the table in the test module
```

Machine: four cores of an Intel Xeon at 2.1 GHz, 15 GB of memory, Linux.

**Shared files changed:** none. The three modules are registered as examples, each by a file of its own. No declaration is generated. No production, CI, command or policy change.
