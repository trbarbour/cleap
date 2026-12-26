# Report: step M73 (advice from a point that fails)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-726.md`, M73 · base: main 68857cce, Lean 4.36.0 · experiment: `Cleap/Bridge/M73Hint.lean` · tests: `M73Tests.lean` · measurement: `scripts/m73` · trace: `doc/trace/M73.md`

**The hint is safe to use, and it isn't worth using.** Step M61 proposed to let a point that fails say which remainder to try first, and to choose the hidden unknown better. Both were built and measured on 8,900 new systems.

- **Which remainder first hardly matters.** Over 1,813 hidden unknowns, starting near the point that failed took 11,027 classes in place of 11,037. It was better in 17 cases and worse in 22.
- **Which hidden unknown first matters a lot, and no advice here finds it.** The best choice needs 810 classes in all, and the written order 2,085. The four kinds of advice need between 1,970 and 2,460.
- **The reason is that hints are rare.** In 1,813 first looks there were 746 points and only 81 hints. The other 986 looks gave nothing to go by.
- **All 527 systems on which the finder gives up get a point**, with every kind of advice, within 151 of the 256 classes allowed.

**Recommendation:** keep step M61's search as it is: the remainders upwards, and the hidden unknowns as written. For large systems one look at each unknown first is worth a try. No rule, table, finder or default is changed by this step.

## 1. What is advice, and what is evidence

A **hint** is a point that satisfies the rows of step M44 and fails a condition on remainders. `no_lift` proves that no hidden number completes *this* point. It says nothing about other points, so it is used only to choose what to look at next.

Advice has two parts, and each is any function:

- An **order of the children**: which remainder of an unknown is visited first.
- A **rank of the hidden unknowns**: which one is taken out first, if wished after one look at each.

| | What it does |
| --- | --- |
| `upwards` | the remainders `0, …, d - 1`, as in step M61 |
| `near` | the remainder of the failed point first, then its neighbours |
| `moved` | the failed point is moved to each remainder; the one that fails the fewest needs comes first |
| `written`, `smallest` | the unknowns as given; the smallest magnitude first |
| `looked` | one look at each unknown, then as given |
| `nearest` | one look at each, then by how many classes the nearest failing condition can need |

**The answers carry their proofs in their types.** A point comes with the check on the original rows. An exclusion comes with a tree that step M61's check accepts, and each part of the tree is built with its acceptance. So the reply "refused", which step M61 needed, isn't there any more.

| Theorem | Says |
| --- | --- |
| `Answer.unsolvable`, `solve_excl` | an exclusion holds for the original rows and the original term, with any advice |
| `Answer.solvable`, `solve_result` | a point solves the original rows, and the term has a value |
| `no_quarrel` | two kinds of advice can't lead to different answers; one can lead to none |
| `excluded_once` | the tree covers each point exactly once, whatever the order of the visits was |

**The tree and the search are kept apart.** `kidsUp` puts the children into the order `0, …, d - 1` after the visits, and gives nothing if one is missing. The theorems on exclusions use only step M61's check of the tree.

## 2. Examples and controls

| Example | Result | Theorem |
| --- | --- | --- |
| A hint that helps | two classes in place of three | `helped_costs` |
| **A misleading hint for the remainder** | three classes in place of two | `astray_costs` |
| **A misleading hint for the hidden unknown** | four classes; three without the hint, two as written | `lured_costs` |
| **The point that step M61 missed** (`Q:734`) | through its last unknown still missed, with each order of the children; found through another unknown | `missed_alone`, `missed_found` |
| **A missing child**: advice that names a remainder twice, or none, or one that isn't there | no exclusion; the answer is `open` | `child_missing`, `joined` |
| The same advice where there is a point | the point is still found | `still_found` |
| The visits backwards | the same tree, with the children in the certificate's order | `clash_orders` |
| Too few classes or steps, also during the first looks | stopped, with the unknown at which it ended | `cut` |

**Why `Q:734` stays open there.** The finder gives up on a class where every remainder is fixed. No order of the visits changes that.

## 3. The measurement

`scripts/m73/PROTOCOL.md` was written before the new systems were made. A trial on step M61's systems came before it. After that trial I added the advice `looked`, to tell the effect of the looks from that of the score. The new systems have the shapes of steps M36 and M45, with seeds that no step has used. The limit is 256 classes for all hidden unknowns of a system together, and every class counts, also those that lead nowhere.

**Who needs it.** The finder on the original rows finds 3,157 points and 5,216 exclusions. It gives up on 527 of the 8,900 systems, and the rest of this section is about these.

**Classes in all**, with the remainders upwards:

| | Up to 4 unknowns, any coefficients | Up to 4 unknowns, last one `0, ±2` | 5 to 7 unknowns | All | Most in one system |
| --- | --- | --- | --- | --- | --- |
| Systems | 187 | 168 | 172 | 527 | |
| As written | 525 | 322 | 1,238 | 2,085 | 128 |
| Smallest magnitude first | 459 | 378 | 1,623 | 2,460 | 151 |
| One look at each | 528 | 322 | 1,136 | 1,986 | 130 |
| One look at each, then by the hint | 412 | 335 | 1,345 | 2,092 | 108 |
| **Best unknown, known afterwards** | 245 | 203 | 362 | **810** | 13 |

- **The looks give a small gain, and the score doesn't.** With the looks 351 systems have an answer within two classes, without them 329. The score of the hint is better than the looks alone in 30 systems and worse in 42.
- **A few systems make most of the difference.** In half of the systems one class is enough, with every advice.
- **418 of the 527 systems have a point at some first look.** So most of what the best choice saves is to know which look that is.

**The order of the remainders**, for each of the 1,813 hidden unknowns alone:

| | Classes | Fewer than upwards | More |
| --- | --- | --- | --- |
| `upwards` | 11,037 | | |
| `near` | 11,027 | 17 | 22 |
| `moved` | 11,012 | 25 | 8 |

Of these 1,813 hidden unknowns 22 have no answer: 18 are `open` like `Q:734`, and 4 reach the limit. This is the same with each order.

**Exclusions.** Where the finder excludes, two pairs of advice were run for their trees. All 10,432 runs exclude too, with 10,640 leaves in all.

**Taking turns.** After the run I computed from the same figures what one class for each hidden unknown in turn would cost: 2,286 classes, and at most 66 in one system. That is no gain in all, but a better worst case. No program does this.

**Checks of the runs.** The script puts each point into the original guards. It checks that each hint satisfies the rows, and that no hidden number completes it. It works out each derivation of each leaf with step M61's code, and for products up to 4,096 it looks up every vector of remainders in exactly one leaf. The classes of all 6,324 runs with advice on new systems, and 12 on `Q:734`, are computed again from the looks and the single columns, and agree.

This is a finite computation on generated systems. It says nothing of real queries. No times were measured.

## 4. What this suggests

- **P1. Leave the order of the remainders as it is.** The gain is a tenth of a percent, and the hint is seldom there.
- **P2. One look at each hidden unknown first**, only for five unknowns or more. For fewer it gains nothing.
- **P3. The finder is the place to improve.** 986 of 1,813 first looks gave neither an answer nor a hint. A limit that depends on the class, or a second try with the rows divided otherwise, would do more than any order. `Q:734` is such a case too.

## 5. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M73Tests`; `scripts/m73/run.sh DIR` (about two minutes after `lake build`).

**Run locally**, all with exit code 0, on Lean 4.36.0 and main 68857cce with this step: `lake build --wfail` (2,425 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the script. **Left to CI:** `scripts/test-checks.sh a` to `d`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M73Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M73Tests`. **Finite checks, not proofs:** section 3, where the program runs as compiled code.

**Open:** that the search finds each point that some advice finds isn't claimed, and `missed_alone` shows that it can fail. Whether another score would come closer to the best unknown isn't known.
