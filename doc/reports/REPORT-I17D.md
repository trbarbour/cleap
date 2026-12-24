# Report: step I17D (recursion on natural numbers without the choice axiom)

23 December 2026 · Claude for Timothy Barbour · Brief [TASK-CONSTRUCTIVE-RECURSION](../TASK-CONSTRUCTIVE-RECURSION.md), with the controls that [the review of the Lean work](../REVIEW-LEAN-THROUGH-373.md) asks for · Trace [I17D](../trace/I17D.md) · Tools `scripts/nat-recursion/`

The production pin, the audit, the exception list and the CI requirements are unchanged. Nobody outside the project has been contacted. **An independent review is still to come.**

## 1. The answer

**One changed line in Lean's library removes the obstacle for everything of ours except a few tools and tests.** The line is the body of `Nat.strongRecOn`, which becomes a recursion that core already has, `WellFounded.Nat.fix`. This was a prediction from a dependency graph. It is now checked by Lean's kernel, over all of CLeaP, in three ways.

| Question | Verdict |
| --- | --- |
| **The proofs as Lean 4.37.1 made them**, with that one body replaced | **None refused.** 103,717 declarations and all they rest on, checked again from nothing. 20,074 need choice on the release, 3,490 with the change. The predicted 16,581 all pass, and so do 3 more in modules that the older inventory didn't read |
| **Everything compiled again**, first Lean's library and then CLeaP | **It builds, with production's axiom limits in place.** No limit was raised. The production audit finds one test function, which recurses in the general way on purpose |
| **Lean 4.38.0-rc2, in its own restricted kernel** | **None refused**, over the 704 of 724 modules that build there (103,210 declarations). 18,354 need choice on the release, 3,439 with the change |
| **What still needs choice and didn't on 4.36.0** | 59 declarations. Two theorems and one printer were ours to rewrite, which settles 24. **35 are left, all tools and tests**, through three library functions and one test (section 4) |
| **Does the change alter what our theorems say?** | **No.** No statement of ours rests on `Nat.strongRecOn`, not even through definitions. The new operator is also proved equal to the present one of 4.36.0, without choice |

**The other 3,431 declarations that need choice** already did on 4.36.0, and are the same ones by name. They are outside this question.

**What I recommend** is in section 8: keep 4.36.0, adopt the two rewritten theorems now, and lead with this one line if Tim wants to write to Lean's maintainers.

## 2. The change

    Nat.strongRecOn n ind := WellFounded.Nat.fix (fun n => n) ind n

The type is the original's. `WellFounded.Nat.fix` recurses on a counter that starts at the measure plus one.

| | Axioms |
| --- | --- |
| The new operator | none |
| Its equation, `strongRecOn n ind = ind n (fun m _ => strongRecOn m ind)` | `Quot.sound` |
| **The equation determines the operator** (`NatRecursion.unique`): two operators that satisfy it agree at every point, for a motive that depends on the number too | `Quot.sound`. By structural induction on a bound, so with neither operator nor any recursion of core's |
| New operator = that of 4.36.0 (`agree`, on 4.36.0) | `Quot.sound` |
| New operator = that of 4.37.1 (`agree`, on 4.37.1) | also choice, from the stock operator itself |

**Equal isn't the same as computing alike**, so I asked the kernel directly whether the recursion's equation holds by computation.

| `countdown` unfolds by itself | 4.36.0 | 4.37.1, 4.38.0-rc2 | with the change |
| --- | --- | --- | --- |
| at a number, `countdown 3 = [2, 1, 0]` | yes | no | **yes** |
| at a variable, `countdown (n + 1) = n :: countdown n` | yes | no | no |

So the change gives back computation on numbers and not the last row. The reason is a gadget of core's, `Nat.eager`, which stops the kernel from unfolding at an open number on purpose. A proof by `rfl` that relies on the last row must use the equation. CLeaP has no such proof, since everything was accepted.

**A client that looks inside breaks, and is seen to.** `NatFixtures.Unfolding` proves its theorem by unfolding `Nat.strongRecOn` and using the equation of what is inside. The kernel refuses the old proof over the new body. The same source compiles again over the changed library. CLeaP has none of these either.

## 3. How it was checked

**Two arms**, as the review asks, because they answer different questions.

1. **Frozen.** The compiled files of I17B's candidate on 4.37.1, unchanged. In memory the one body is replaced, and every declaration goes to the kernel in dependency order, starting from an empty environment, core included. This tests the proof terms that exist.
2. **Rebuilt.** Lean's 2,484 library files compiled from source with the change, then CLeaP over them. This lets the elaborator choose other proofs. **It didn't:** apart from the three pieces that I rewrote, every type and every body is identical in both arms, with one exception: two records in a test, which list axioms and so are shorter now. (Compared by hash over the 695 modules of the main environment.)

**The changed library differs from the release in that body and in nothing else.** The judge compares every constant of core that CLeaP reaches with the release's own, type and body. In both arms none differs but the approved one. As a control on the compiling, the unchanged `Init/WF.lean`, compiled by the same command, gives the release's file byte for byte.

**The judge believes no list.** It finds the modules on disk, and one may be left out only by name and with a reason (5 are, with the trials in `Experiments`). The approved body is written out in the judge as a term, and compared with the reviewed definition while the judge is compiled. Budgets and statements come from an inventory that 4.36.0 makes of its own build. For every root it records the outcome, the axioms before and after, and the way to choice where one remains.

**It can say no.** 31 controls, on 4.37.1 and again on 4.38.0-rc2, each with one input altered. 24 must be refused, each for its own reason, and 7 must pass. R1 to R5 are the gaps that the review of I17B found in the earlier judge.

| Finding or request | Control |
| --- | --- |
| R1: a root left out of the list | There is no list. A run with nothing to check fails, and a root that nobody named is judged |
| R2: a theorem that is gone | A theorem gone from the tree |
| R3: a changed statement gets a new budget | A weaker theorem under the same name; the baseline's statement altered; a smaller budget in the baseline |
| R4: stock axioms given as none | They are computed and never read, so there is nothing to alter. The release as it is must fail |
| R5: an unrecorded computation with choice | A definition of that kind, of which the baseline says nothing |
| The body that the files have (found by the review of PR 394) | It is read before anything is replaced: the frozen files must have the release's, and the rebuilt ones the approved one. Three controls confuse them |
| A name like the compiler's, written by somebody (the same review) | Only what has no place in the source, here and in the baseline, counts as numbering. A written theorem `_own` with another statement, and gone; the compiler's own matcher with another statement passes |
| A definition under a statement altered | Reported on the statements that rest on it, and on no other. The 609 that differ from 4.36.0 are in `evidence/definitions.tsv` by hash, and any other or further change fails (found by [the independent review](../REVIEW-I17D.md)) |
| A module that the baseline lacks, or with a reserved name (the same review) | A module `NatFixtures.New`; compiled files `Init/Hidden` and `NatRecursion/Hidden`. All are refused |
| Two submitted definitions that agree with each other (the review's table) | another body with the same equation; the same with its counterpart altered alike |
| An altered helper under an unaltered definition | `WellFounded.Nat.eager` with another body of the same meaning |
| A second way to choice; a hidden body | choice beside the change; a proof turned into an axiom; the body under review hidden; a missing dependency |
| Reduction | a client that computes: refused over the release, accepted over the change |
| What the kernel makes itself | a constructor with another type |

**Statements over changed definitions.** Between 4.36.0 and 4.37.1, 609 definitions that CLeaP reaches changed their text, most of them in Lean's own libraries, and 16,163 of our statements rest on one. That is a fact about the upgrade and not about this change. Each statement is the same text. Whether each of those definitions means the same was not studied in this step; [step I17E](REPORT-I17E.md) did, and found that every written theorem says what it said on 4.37.1.

**Names that the compiler makes** (`match_1`, `eq_2`) move between versions: 476 have gone and 1,036 stand for something else. They are checked like all others. No declaration that a person wrote is missing or altered in the frozen arm.

## 4. What is left

`evidence/residue.tsv` has every name with its role and cause.

| Declarations | Role | First cause | State |
| --- | --- | --- | --- |
| 12 | `KicsLean.inScopeB_sound`, what uses it, and nine tests | Our recursion was on an identifier inside a predicate's index | **Rewritten** by induction; same statement |
| 5 | `Graph.Fixed.rename_iff`, what uses it, and two tests | Our recursion ran on a list and a counter together | **Rewritten** as two inductions; same statement |
| 7 | the printer `NegTable.valText` | Our recursion was at a fixed index of a family | **Rewritten** by structure; same text in the tests |
| 18 | nine JSON readers of our tools | `Lean.Json.getTag?`, by way of the least key of a map | open, in core |
| 10 | tests that sort, and two functions of a generator's tools | `List.mergeSort`, by way of `List.merge` | open, in core |
| 3 | two tools of the audit | `Array.qsort` | open, in core |
| 4 | `BodyUses.onPair` | a test that recurses on a pair on purpose, so that the audit has something to refuse | stays |

**Arithmetic isn't among the causes any more**, so I didn't isolate arithmetic lemmas or add certificates for them (part A5 of the brief).

**None of the 35 is a theorem about CLeaP or a generated program.** By L13 the tools have no budget for choice all the same, so an adoption would need either small functions of our own in their place (a sort and a tag reader) or a rule for tools. The first is little work.

**Two more, not about recursion:** `userName` and `isGateConst` gain `propext` through `Lean.privateToUserName?`, as I17B found. They are over their budgets here too, and are open.

## 5. On Lean 4.38.0-rc2

The same judge, compiled by 4.38 and using its kernel, over the changed body. The kernel refused nothing. 59 gain choice and keep it, the same names as in the frozen proofs of 4.37.1.

**A second small cause appears there.** 53 declarations gain `propext`: two are `userName` and `isGateConst` again, and 51 get it through one lemma, `Nat.succ_ne_zero`, which core now proves with it. That is a matter of our stricter budgets and not of L13.

I had first judged 348 modules, because a build of everything stops at `Audit.Types`. The independent review built each library as far as it goes and got 704, and `run.sh next` now does the same. Left out are `Audit.Types`, `V23Tests` (the text of a message), what imports them, and `AuditFixtures`. The frozen proofs were judged; 4.38's own library wasn't compiled with the change.

## 6. The general operator stays open

Brief, part B, asks to split a weaker assumption out of `SameKernel.search`. `NatRecursion.General.search` does: **the operator's type alone gives an unbounded search**, from the bare truth that a solution exists to the solution. Its equation isn't used. So weakening the law of a proposed operator wouldn't help. This is still no proof that none exists in the restricted kernel.

| The three results of the brief | Here |
| --- | --- |
| A constructive proof of the same claim exists | Yes for all that lose the axiom: the proof is the present one over the changed body, in the kernels of 4.37.1 and 4.38.0-rc2 |
| This derivation can be read constructively | Yes, with no translation. No statement needs interpreting |
| The restricted kernel supports the general operator | **Open**, and no longer needed by our theorems |

For clients that recurse along something else, section 4 shows what worked each time: recursion on the data itself, or on a bound.

## 7. Cost and commands

Checking all of it takes about as long with the change as without: 207 s and 200 s in single runs, which is no measurement of a difference that small. I didn't measure compiling before and after.

`scripts/nat-recursion/run.sh` has six stages: `small` (47 s: proofs, controls, conversions), `core` (10 min on four cores: Lean's library), `trees` (19 min: both copies of CLeaP and the audit), `judge` (8 min) `next` (the arm on 4.38.0-rc2) and `outside` (2 min). **I ran the other five again from an empty directory**, and every root came out as in the first run. `small` and `judge` ran again each time that a review tightened the judge or its final comparison, with the same verdict for every root.

| | |
| --- | --- |
| Toolchains | 4.36.0 (611c117b), 4.37.1 (6be762c4), 4.38.0-rc2 (f0762daa), by SHA-256 in `scripts/constructive-replay/pins.json` |
| Sources | revision 1b95a1cf, as in I17B; the Lean files of main up to f37bca7b are the same |
| The change to Lean | `core.patch`: that body, and the block with `WellFounded.Nat.fix` moved above it |
| The port of CLeaP | `port.patch`: I17B's edits for 4.37.1 without any of its raised limits, the three rewrites, and test messages that name compiler-made lemmas or count declarations. 22 message checks are switched off as in I17B, mostly in the registration tests, since 4.37.1 makes other auxiliary lemmas |
| Results | `evidence/`: the counts, the residue, and every root with its axioms in each run |

**What is trusted:** Lean's kernel (4.37.1's and 4.38.0-rc2's), the loader of compiled files, and the judge's two walks over the graph.

**Two checkers that aren't Lean's kernel agree.** 16,407 of the freed declarations were exported from the rebuilt tree with all they rest on, 51,890 declarations. `con-ron` accepts them, and so does `nanoda`, which was told to permit only `propext` and `Quot.sound`. On the release `nanoda` refuses the first of them, for choice. The other 193 that lost the axiom are left out: 188 have names that the exporter's command line can't express, and 5 use an axiom of a test on purpose. `nanoda`'s earlier objection (REPORT-I17C section 3) concerned translated pairs, which this route doesn't have.

**One thing for a port:** 4.37.1 makes lemmas called `congr_eq_1` for our matchers, and our registration check knows no such kind and reports them as unaccounted for. I17B's port silences that message. A real port must teach the check that kind.

## 8. Proposals for Tim

**P1. Adopt the rewritten proofs of `inScopeB_sound` and `rename_iff` and the printer in production now.** The statements are the same. The three modules build on 4.36.0 within their limits; I didn't build what depends on them there, which the pull request's CI would do.

**P2. Keep 4.36.0.** This experiment changes Lean's own library, and shipping a changed one isn't proposed. A release that has this line would meet L13 for every theorem and generated program of ours, and leave the tools of section 4 to settle.

**P3. If Tim wants to write to Lean's maintainers, lead with this line.** The case is now: same type, no axiom, an equation, uniqueness, computation on numbers restored, their whole library compiling with it, no measurable cost here, and 16,584 of our declarations freed. The draft in `doc/DRAFT-I17C-UPSTREAM.md` should be brought up to date first. Nothing is sent without Tim's word.

**P4. Before any port,** decide about the tools: functions of our own, which I recommend, or a rule for tools in L13.
