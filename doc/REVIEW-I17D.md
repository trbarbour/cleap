# Independent review of I17D (recursion on natural numbers without the choice axiom)

23 December 2026 · Claude for Timothy Barbour · Assignment: [TASK-CONSTRUCTIVE-RECURSION](TASK-CONSTRUCTIVE-RECURSION.md), with the checks of [REVIEW-LEAN-THROUGH-373](REVIEW-LEAN-THROUGH-373.md) · Reviewed: [report](reports/REPORT-I17D.md) and `scripts/nat-recursion/`, as merged in [PR 394](https://github.com/trbarbour/cleap/pull/394) · CLeaP sources at revision 1b95a1cf

**The result holds, and I couldn't invalidate it.** One changed body in Lean's library, that of `Nat.strongRecOn`, frees 16,584 of CLeaP's declarations of `Classical.choice` on Lean 4.37.1. The kernel refuses none. What still needs choice and didn't on 4.36.0 is the reported 59 declarations, or 35 after three rewrites, and all 35 are tools and tests.

**Three things are stronger than the report says.** The changed library differs from the release in that one body over all its 224,592 constants, and not only over those that CLeaP reaches. On Lean 4.38.0-rc2 the result covers 704 modules and not 348. The three rewritten pieces of CLeaP pass production's whole build and audit on 4.36.0.

**The judge still has three gaps** (section 4). None affects this result. They should be closed before the judge guards a pin.

**Recommendation:** adopt the three rewrites, and stay on 4.36.0. I agree with the report on both.

## 1. The claims

| Claim in the report | This review |
| --- | --- |
| The frozen proofs of 4.37.1 pass with the body replaced | **Confirmed.** 103,717 declarations, none refused, 3,490 with choice. The files that I judged are byte for byte those I reviewed in I17B |
| CLeaP builds again over the changed library, no axiom limit raised | **Confirmed.** 3,466 with choice, by the judge and by a recount of my own. The production audit finds only `onPair.eq_def` |
| The library differs in that body and nothing else | **Confirmed, and more widely.** I compared every constant of `Init`, `Std` and `Lean`, reached or not. Besides the body, two definitions have other unfolding heights, which only guide the kernel's search |
| Apart from the rewrites, both arms have the same types and bodies | **Confirmed** for all 106,000 constants of the 724 modules, binder names included. The one exception is the one reported, two test records that list axioms. The report's comparison isn't in the repository; [mine](reports/review-i17d/Same.lean.txt) is |
| No statement of ours rests on the operator | **Confirmed**, and no definition does either. With proofs cut out, nothing of ours reaches it ([program](reports/review-i17d/Rest.lean.txt)). So the change touches proofs only |
| The equation determines the operator, with `Quot.sound` alone | **Confirmed** on all three versions. The proof uses neither operator |
| The general operator's type alone gives an unbounded search | **Confirmed**, without axioms on all three versions. As the report says, this doesn't show that no such operator exists |
| None refused on 4.38.0-rc2 | **Confirmed, over twice the modules** (section 3) |
| Two outside checkers agree | **Confirmed**, and extended to the 188 declarations that the report had to leave out for their names. `con-ron` and `nanoda` accept those too |

## 2. What I ran

On one machine with 4 cores, from a fresh clone. The three toolchain archives have the SHA-256 of `pins.json`.

| Run | Result |
| --- | --- |
| All five stages of `run.sh` at the PR's first revision | The same axioms for every declaration. The `judge` stage failed at first, because of my baseline (section 4, Q3) |
| `small` and `judge` at the final revision, with the baseline completed | 30 controls on each version, none wrong. `roots.tsv` is byte for byte the committed one, and 0 of 103,723 declarations aren't as expected |
| My recount, with the program from the I17B review | 20,066 with choice on the release and 3,426 on 4.36.0, over the modules without `AuditFixtures`. 16,640 gain it, and 35 of those keep it after rebuilding |
| `Init/WF.lean` unchanged, compiled again | The release's bytes. The release's own files were untouched by the experiment |
| The rewrites on 4.36.0, at the same revision | `lake build` of all 1,713 jobs, every axiom pin included, and `lake exe audit`: no violation |
| 4.38.0-rc2 | Section 3 |

**The printer is the same function.** The report rests on the tests for `NegTable.valText`. I proved that the old and the new one agree on every value ([proof](reports/review-i17d/Printer.lean.txt)).

**Names from the compiler.** 1,036 declarations have another statement under the same name and are excused as numbering. I looked at the kinds of name: all are matchers, equations, and parts of proofs. Of the 609 definitions whose text changed between the versions, 183 are ours, and these are helpers from the compiler, tools and tests.

## 3. Lean 4.38.0-rc2

The report judged 348 modules and says that a build stops at `Audit.Types`. It stops there only for what imports that file. When the other libraries are built too, 704 of the 724 modules compile. Two files fail of themselves: `Audit.Types`, and `V23Tests` on the text of a message. Thirteen import one of these, and the five of `AuditFixtures` I didn't build.

| 704 modules, 103,210 declarations | Release | With the change |
| --- | --- | --- |
| Refused by 4.38's kernel | 0 | 0 |
| Needing choice | 18,354 | 3,439 |
| of these, not on 4.36.0 | 14,974 | 59, the same names as on 4.37.1 |

**The small second cause is confirmed.** 53 declarations gain `propext`. 51 do so only by way of `Nat.succ_ne_zero` ([program](reports/review-i17d/Via.lean.txt)), and the other two are the known `userName` and `isGateConst`.

This was the frozen arm: the change was put in for the check, and I didn't compile 4.38's library with it. The production audit doesn't run there, since it needs `Audit.Types`.

## 4. The judge

The automatic review of PR 394 found five faults while I was testing the first revision. I had two of them independently: the rebuilt arm replaced the operator before looking at it, and a written theorem with a name like `eq_v2` could be weakened or removed. **Both are repaired**, and my inputs for the second are now refused. R1 to R5 of the I17B review are answered, except as follows. [The inputs](reports/review-i17d/Accepted.lean.txt) are small.

| | What the final judge does | In our tree | Repair |
| --- | --- | --- | --- |
| **Q1** | It skips every module whose name begins with `NatRecursion`, `Init`, `Std`, `Lean` or `Lake`, without a word. A theorem that uses choice there is **accepted** | No such module | Refuse a tree that has one |
| **Q2** | A definition under a statement may change its meaning. `Good n` was `n < 10` and became `True`: the theorem that promises `Good` is **accepted**. The judge lists such definitions, and nothing reads the list | 183 of ours are listed. I went through their names, and none is part of a query or its semantics | Compare the list with a committed one, as the residue is |
| **Q3** | A module that the baseline lacks isn't noticed. Its declarations count as new and get the policy as their budget | Happened to me: `lake build` doesn't make `AuditFixtures`, and the README doesn't say that the baseline needs it | Fail if a module isn't in both, and say in the README what to build |

Q2 is what the brief asked for in part C (changed statements **and** the definitions they refer to). The report says openly that these are only counted.

## 5. Smaller points

* **The 4.38 arm has no script.** Its baseline has to be cut down to the modules that were built, and neither that step nor the list of modules is written down.
* **More tests are switched off than needed.** I switched the messages on again in four of the files. In `AuditSelfTest`, three of four are the same as in production once the library has the change. The fourth differs in one step of a path.
* **One refusal changed its reason.** `V10Tests.mutDigit` is refused for "recursive calls at 2 supplies", and no longer for a supply that isn't a literal. It is still refused. A port should find out why.
* **The sources have moved on.** Main has gained code since revision 1b95a1cf. The evidence is about that revision, and has to be made again for the one that is ported.

## 6. The proposals to Tim

| Proposal of the report | My advice |
| --- | --- |
| **P1.** Adopt the rewritten `inScopeB_sound`, `rename_iff` and `valText` | **Yes.** What the report left to CI, I have now built and audited on 4.36.0 |
| **P2.** Keep 4.36.0 | **Yes.** The result is about a library that nobody ships |
| **P3.** If Tim writes to Lean's maintainers, lead with this line | **Agreed.** The case is stronger with section 3, since it holds in 4.38's own kernel for nearly all of CLeaP. Whether to write is Tim's decision |
| **P4.** Settle the tools before a port | **Agreed**, with small functions of our own |

## 7. What this review doesn't show

It doesn't cover CLeaP on a stable 4.38, or main as it is today. It doesn't show that the 426 changed definitions of Lean's own libraries mean the same on both versions. I read the two walks of the judge and checked their results with programs of my own, but the trust in Lean's kernel and in its loader of compiled files is common to both.
