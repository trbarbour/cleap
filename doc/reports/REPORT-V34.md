# Report: step V34 (which validation decisions depend on settings where the question is asked)

24 December 2026 · `doc/TASK-LEAN-PARALLEL-501.md`, V34 · All four items done. Baseline `fc3044219e04c35b14e88c5f5226a5a1c39301d9`, Lean 4.36.0. The branch starts from that commit. Test-only: production, the class and its checks are untouched. Everything below is about the baseline, and says nothing of later repairs.

**No single setting tried here made a guarded validator accept a wrong unit. Many made production's checker refuse a good one.** The guarded validators are production's checker and step V31's experimental validator with both repairs. The unit, its evidence and its module were the same throughout. What changed was one declaration, attribute, import order, limit or transparency in the asking module.

**Nearly all of the dependence has two sources**: the statement and the written unit are elaborated in the asking scope.

- V31's fixed templates remove the second. V31's direct obligation compares the statement, but at the baseline the statement is still elaborated in scope, so a good unit can be refused there.
- With the statement also fixed from names, the answer was the plain one except under three settings of the fixtures: a caller's `withReducible`, 5 thousand heartbeats, and recursion depth 5. All three withhold.

**New here, and needing no macro**: in a namespace that has a declaration whose name ends as the unit's does, the baseline's statement means that declaration. Production then refuses the good unit.

Single settings are the scope of the first sentence. [V31](REPORT-V31.md) found that an instance *and* a macro together make the baseline's production accept a wrong unit, and that a hostile macro on `V23Rec.Obl` makes it take another unit's theorem. Both findings stand. The macro on `Obl` used here is a harmless one.

## 1. What is fixed, and who decides (item 1)

`V34Matrix.expected` writes the obligation as a term from the unit's five names. `V34Matrix.types` holds the types of `honest`'s three functions and the one instance constant, `List.L.instNonDet`, in their equations. Both are in a module that the settings don't reach. The record is checked and pinned there.

`scripts/v34/uses.lean` walks the 568 constants of the project that production's path reaches. 36 of them name an operation of Lean's that a scope or limit can influence (`scripts/v34/uses.txt` has them all).

| Who | What it decides | What it depends on |
| --- | --- | --- |
| Kernel | that the theorem proves its statement. It is also asked directly in the matrix's `kernel` column, for comparison only | the environment. No scope, transparency or notation |
| Structural comparison (`==`) | that the evidence has the obligation's type; that an arm is the written arm | the two terms, so whatever elaborated them |
| Elaborator | the statement (`V24Decide.oblType`), the written arms (`V24Checker.written`, `V29Write.fuelArms`) | notation, macros, instances, current namespace, reducibility, transparency, limits |
| Reader | the arms (`getUnfoldEqnFor?`, telescopes), the numbers of the sites (`whnf` in `sitesIn`, `handedTo`), the term read from the body (`reduceMatcher?`, `whnfR`) | transparency and limits |
| Conversion (`isDefEq`) | the functions' types (`misfit?`), the class's statement (`UnitClass.obligation`), parts without runs (`sameRuns`) | reducibility, transparency, unification hints, limits |
| Instance search | the instances in the reader's own comparisons (`checkMatcher`, `checkArms`, `fuelFault`) | instances in scope, limits |
| Printer | the reason shown. It chose no stage in any row | `pp.*`, open namespaces |

## 2. The units (item 2)

`Cleap.Bridge.V34Unit` declares them by hand, with their evidence. The fixtures import it.

| Unit | What it is | Plain answer of production's checker |
| --- | --- | --- |
| `honest` | V26's copy of `List.filter`; its predicate's type is spelled by an alias, `Named` | accepted |
| `renamed` | other names for bound variables | accepted |
| `succ` | `Nat.succ n` for `n + 1`: the same meaning | refused by the comparison, which is stricter than needed |
| `twice`, `shared`, `box` | controls of V26, V30 and V31: an alternative run twice, two calls at one site, a result in a box | refused |
| `honest` with `renamed`'s theorem | evidence about another unit | refused by the evidence |

The texts of the controls are the baseline's own (`V26Tests.same`, `V30Tests.inBox`, `boxed`), under other names. No existing unit is changed.

## 3. The matrix (items 2 to 4)

The answers for `honest`, by stage. "Both" is V31's validator with its two repairs. "Fixed" is the same validator on the statement of section 1. "Yes" means accepted. The whole matrix, with seven trials, twelve columns and the reasons, is `scripts/v34/baseline.tsv`. The columns include the literal statement, Lean's and the kernel's conversion, the body's reading and both written texts.

| Setting, alone in the asking module | Production | Both | Fixed |
| --- | --- | --- | --- |
| none | yes | yes | yes |
| `` local macro_rules \| `($x + 1) => `(Nat.succ $x) `` | comparison | yes | yes |
| the same rule and Lean's own, in two imported modules, Lean's first | comparison | yes | yes |
| the same two, Lean's last; wherever the units stand among the imports | yes | yes | yes |
| `local macro_rules` that puts `id` around `V23Rec.Obl` | own checks | direct obligation | yes |
| `local infixl:65 " + "`; `local notation "occTerm"`; `variable {α} [NonDet α]` | yes | yes | yes |
| `local instance` for lists with the same runs | own checks (matcher) | yes | yes |
| `namespace Other`, which has `Other.Cleap.Bridge.V34Unit.honest.G : Nat` | own checks | elaboration | yes |
| `namespace Alias`, where that name is an abbreviation of the level | mentions | mentions | yes |
| `open Other`, `open Alias` | yes | yes | yes |
| `attribute [local irreducible] Named` | own checks | elaboration | yes |
| the same with a `local unif_hint` for `Named` | yes | yes | yes |
| `attribute [local irreducible]` on the units' functions, or on the term and table | yes | yes | yes |
| `attribute [local instance_reducible] Named` | yes | yes | yes |
| caller's `withReducible` | own checks | elaboration | **sites** |
| caller's `withReducibleAndInstances` | own checks | elaboration | yes |
| `instance_reducible Named` under `withReducible` | own checks | sites | **sites** |
| `instance_reducible Named` under `withReducibleAndInstances` | own checks | yes | yes |
| `withTransparency .all`; `smartUnfolding false` | yes | yes | yes |
| `maxHeartbeats 5` | own checks | elaboration | **comparison** |
| `maxHeartbeats 100` | writer | yes | yes |
| `maxRecDepth 5` | own checks | elaboration | **elaboration** |
| `maxRecDepth 13` | own checks | elaboration | yes |
| `maxRecDepth 34`; `synthInstance.maxHeartbeats 1`; `synthInstance.maxSize 1` | yes | yes | yes |
| `pp.all true`; `pp.maxSteps 1` | yes | yes | yes |

- **Under `withReducible`** the sites are read as `? ?r ?r`: their numbers are read by `whnf`, which unfolds only what is reducible there.
- **`[local reducible]`** on the imported alias is refused by Lean without `allowUnsafeReducibility`, so it isn't a supported setting. The refusal is pinned.
- **All options.** `scripts/v34/options.lean` tries 302 other values for the options that are Boolean or numeric. Two changed an answer, each to a refusal: `synthInstance.maxSize 0` and `maxRecDepth 1`. Seven changed a displayed reason only. 475 of the 701 options are not tried: they trace, profile or lint, or have neither kind of value. The sweep sets options by `withOptions`, which doesn't reach the heartbeat limit; the rows above set that one in the core context.

**Spellings of the theorem** (`V34Spelling`). Other binder names and explicit binders are accepted. Metadata, an eta-expansion and a redex are the same statement for Lean's conversion and for the kernel, and are refused as evidence by production and by the fixed statement's validator. So these refusals are conservative.

## 4. After a failure (item 3)

`V34Limits` first asks under 15 heartbeat limits and 11 depth limits, each followed by the same question without the limit. Some limits fail and some don't. Every later question gives the plain answer in all twelve columns. The number of declarations, registered proofs and messages is as before, and so is the reducibility of the unit's functions.

**One limit of this result.** Whether a question succeeds *at a borderline limit*, and at which stage it fails, can depend on what was asked before. With `maxRecDepth 5` the fixed statement's validator stopped at the sites in a new file, and at the elaboration after the questions above. With `maxRecDepth 13` production accepted in a new file and refused after them. I expect that Lean's caches are the reason and haven't traced it. No question without a limit, and no control, was affected.

## 5. The regression suite

    lake build --wfail                  # the four modules Cleap/Tests/V34*.lean are part of it
    scripts/v34/orders.sh               # six import orders, in a directory that is removed; fails if a control is accepted
    scripts/v34/matrix.sh               # makes the matrix again and compares it with baseline.tsv
    lake env lean scripts/v34/uses.lean # compare with uses.txt
    lake env lean scripts/v34/options.lean   # about 3 minutes; compare with options.txt

- **What holds for any version of the checks**: `trySetting` throws if production's checker, or V31's validator with both repairs, accepts a control under any setting. The pinned lines are the answers on the fixed statement.
- **What is a record of the baseline**: `baseline.tsv`, `uses.txt` and `options.txt`. On a later version of the checks a difference from them is information and not a failure. To use the suite there, read the `current` column for `honest` and `renamed`: each refusal is a setting that still takes the exception away.
- `V34Unit` proves the evidence of `box` with a statement of its own where the class's has none, so the suite doesn't rest on how the class states its obligation.

## 6. Trust and what remains

- The headline evidence `V34Unit.honest.occObl` uses `propext` and `Quot.sound`, pinned. No axiom, hole, native evaluation or audit exception is added.
- This is an experiment on named settings, one at a time. It is no proof that no setting, and no pair of settings, lets a wrong unit pass. V31's pair is the known counterexample at the baseline.
- The units are all of `List.filter`'s class, by hand. The options sweep also asks about the lifted `List.filter` and `V26Tests.discard`.
- **For a later owner**: the statement from names removes every dependence on notation, namespace and alias seen here. What would remain is the transparency at which sites are read. Setting it in the validator, as `withDefault` does, should remove that as well. I haven't tried this, since it changes production.

Checks run on this branch: `lake build --wfail` (1,980 jobs), `lake test`, `lake exe coverage` (621 pin files), `lake exe inventory` (885 modules), `scripts/check-*.sh`, `import-bounds.py`, `value_readers.py`, and `matrix.sh` with no difference.
