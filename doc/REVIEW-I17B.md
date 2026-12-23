# Independent review of I17B (constructive replay on Lean 4.37.1)

23 December 2026 · Claude for Timothy Barbour · Assignment: [work streams, "Foundations and upstream", item 1](STREAMS.md#foundations-and-upstream) · Reviewed: [report](reports/REPORT-I17B.md), [brief](TASK-I17B.md), `scripts/conservativity/` as merged in [PR 369](https://github.com/trbarbour/cleap/pull/369) · Tree 3d1eaff2, candidate revision 1b95a1cf

**The central result holds.** I ran the whole reconstruction again and got the same certificate and the same verdict, byte for byte. A recount with a program of my own gives every number in the report's table. All 16,640 declarations that gain `Classical.choice` on Lean 4.37.1 lose it again when the three recursion declarations get their constructive bodies, and the kernel refuses none.

**The tools aren't ready to guard a production pin.** The judge catches an altered proof, but it believes the lists it is given (section 4). That doesn't touch the present result, since I checked those lists another way. It has to be repaired before section 8 of the report becomes a CI job.

**Recommendation: stay on 4.36.0.** I confirmed the reason that the report left unchecked: Lean 4.38.0-rc2 refuses the constructive reference itself.

## 1. The three verdicts

| Verdict in the report | This review |
| --- | --- |
| Abstract conservativity: yes | **Agreed, in the scope the report gives it.** Realisation, laws and uniqueness are proved in Lean with the axioms stated. The step to arbitrary derivations is a paper argument by substitution. I find it sound, and it is not a formal proof about Lean's kernel |
| Reconstruction coverage: all | **Confirmed**, for the 103,612 safe declarations of the 718 modules that the audit loads |
| Production eligibility: not yet | **Agreed**, with more to do than the report lists (section 4) |

## 2. What I actually ran

On one 4-core machine, from a fresh clone, with the released toolchains. The hashes of Lean 4.37.1's programs are the ones in `evidence.json`.

| Run | Result |
| --- | --- |
| `run.sh example` | Passes in 2 minutes. Its eight verdict lines equal the committed ones. All controls come out as expected (23 lines; the report says 24) |
| The 4.36.0 baseline, built from source | 13 minutes |
| `run.sh full` | 29 minutes. It ends in failure, as the report says it must, with the same 8 violations and the same 2 pins |
| Evidence compared | Same inputs, toolchain, candidate sources and totals. Ten of eleven result files are identical, certificate (`f079a242…`) and verdict (`76fc26bd…`) among them. The eleventh, `stock-audit.log`, contains the path of the output directory; it has the same 828 T5 findings, all by way of `fixF` |
| My own recount ([program](reports/review-i17b/Recount.lean.txt)) | Axioms of every declaration on 4.36.0, on the stock build and in the certificate: no difference from the committed table |
| Bodies compared across versions ([program](reports/review-i17b/Bodies.lean.txt)) | Section 3 |
| Attacks on the judge ([program](reports/review-i17b/Attack.lean.txt)) | Section 4 |
| Lean 4.38.0-rc2 on the reference | Refused (section 6, P1) |

**Not run:** the program `audit --report`. The counts it is quoted for, 55,404 declarations under rule R9 with 13,454 that need choice, come out of my recount. I used no second kernel: `rebuild`, `verify` and I all rely on Lean 4.37.1's. I am also a Claude, like the author, so this is a separate reading and not a human one.

## 3. Mapping and coverage

**The mapping is the identity, as claimed.** Compared strictly, with binder names, the certificate's 125,324 constants equal the tree's, but for the bodies of `WellFounded.fixF` and `fixF_eq`. The third, `fixGraph_fixF`, isn't reached once the first is replaced. No constant is used without being declared.

**Coverage agrees with the inventory.**

| Part of the tree | Status |
| --- | --- |
| 718 loaded modules, 105,885 constants | 103,612 are roots. The other 2,273 are the compiler's companions (`_unsafe_rec`, `_impl`) and one unsafe loader. **The report doesn't mention them.** The kernel can't check them, and no proof can use them |
| Main environment of the inventory | Every built module of it is loaded |
| `CleapCompat.With`, `.Without` | Outside, but for one pinned constant. I checked all 172 constants: none needs choice, even on the stock build |
| `Experiments`, `BenchY4`, `AuditFixtures`, the programs' own main modules | Outside. The report names only `Experiments` |

**Three points that the report asserts and I tested further:**

- *No second path to choice.* The judge can't show this for the 3,426 declarations that were already allowed choice. I compared, for each, the constants through which it enters. All 3,426 sets are the same as on 4.36.0.
- *Statements unchanged.* The report compares statements as text, so a definition with another body could change what a theorem says. Among 45,453 definitions and types that both versions have, 104 bodies differ, all in tools, tests and Lean's auxiliaries. Of 32,809 audited theorems, **none has a statement that reaches one of them.**
- *80 definitions newly compute by choice.* Reproduced, by running `Relevance.lean` on the baseline too, which `run.sh` doesn't do. None is in the runtime library, generated code or the owners' library. One detail is wrong: not all go through Lean's sorts and searches. `NegTable.valText` and the test `BodyUses.onPair` go through recursions of their own.

## 4. The judge and its controls

**What it refuses.** Beyond the 23 controls I tried a stock body or stock proof left in place, a fourth constant swapped, a definition with another body of the same type, constructors in another order, a damaged recursor, a theorem made opaque, and a definition marked unsafe so that replay would skip it. Each was refused for the right reason. The negative fixtures do exercise the paths that they name.

**What it accepts and shouldn't.** These are faults of a future gate. Section 3 shows that none occurred in the recorded run.

| | Tried | Outcome | Repair |
| --- | --- | --- | --- |
| R1 | Delete a theorem's line from `stock/scope.tsv` | Passes, with one root fewer. The control "missing root" removes it from the certificate only | `verify` lists the roots from the tree itself and compares |
| R2 | A theorem of the baseline that the candidate no longer has | Its name is printed and the run passes | Fail, unless the name is one of Lean's auxiliaries |
| R3 | A hand-written theorem whose statement changed, and whose old budget was no axiom | Passes, with `propext` and `Quot.sound` now allowed | The same rule |
| R4 | A generated computation that uses the recursion, with its stock axioms given as none | Passes | `verify` computes the stock axioms itself |
| R5 | A data definition that computes by the recursion and isn't recorded as generated | Passes. `Relevance.lean` reports such definitions, and never fails | A new definition of this kind outside tools and tests is a failure |

R1 and R4 show that `Scope.lean` is trusted. The report's list of what must be trusted leaves it out. Smaller: the judge doesn't compare reducibility hints, though it says "every field". They can't make a false proof pass.

## 5. The four open findings

| Finding | Judgement |
| --- | --- |
| 1. `Audit.Registration.userName` gains `propext` | **Repair it; no policy is needed.** The cause is as reported: a proof inside Lean's `privateToUserName?`. A structural function of five lines ([program](reports/review-i17b/UserName.lean.txt)) uses no axiom and agrees with Lean's on all 224,592 names of `import Lean`, 67,150 of them private |
| 2. `Cleap.Meta.isGateConst` gains `propext` | The same cause and the same repair |
| 3. The pair instance `instBranchTerm` exceeds its pin | **Needs P3.** It gains choice only in its proof fields; its data doesn't compute by it. The report's first remedy, splitting it into data and proofs, doesn't work on the instance alone: the class holds both, so the class would have to be split |
| 4. The pair instance `instDemandBound` exceeds its pin | The same |

**The class behind findings 3 and 4 is larger than the report says.** It counts 844 generated instances and 18 generated types. In all, 2,431 definitions gain choice only inside proofs or types. About 880 of them look hand-written (not one of Lean's auxiliaries), and about 300 of those are in library modules, such as `instBranchTermLNat` and `instCompletesLBool`. The judge passes them by their rebuilt form without saying so.

## 6. The proposals

**P1, adoption: agree, stay on 4.36.0.** The report's second reason is now checked. On 4.38.0-rc2, `Acc.rec` eliminates only into `Prop`, so `fixF` of `Interface.lean` is a type error, and a small `omega` proof still reports choice. The stable 4.38.0 isn't released at the usual address today. Lean 4.37.1's own source announces the restriction (`Init/WF.lean`, at `Acc.rec'`). So 4.37.1 would be a stop from which this evidence can't go further. This doesn't show that no other realisation exists; I17C asks that.

**P2, checks that read axioms while compiling: leave open until there is a move.** If there is one, the wording "axioms outside the interface" needs care. A walk that stops at `fixF` is what I17B's brief forbids. A walk that goes on through the *reference* bodies is different. Since only those bodies change, it gives exactly the rebuilt axioms, on the condition that the kernel accepts the rebuilt proof. So a file could report "provisional", and only the job of section 8 could certify. That still changes D29, and is Tim's decision.

**P3, definitions that hold proofs: agree in substance, with two conditions.** The production audit already makes this distinction for generated bundles: only what they compute counts there, and their proofs are judged as proofs (`Cleap/Meta/AuditChecks.lean`, check 2). Extending it is consistent with L13. The conditions: it is adopted for all 2,431 definitions knowingly, and R5 is repaired first, so that computing by choice is an error and not a line in a table.

**P4, a limit for compile-time tools: not needed for 4.37.1.** The repair in section 5 removes both cases. Whether tools should have a written limit is a fair question, and can wait.

## 7. Before I17C builds on this

The result can serve as the baseline. Three cautions:

1. Cite the scope as 103,612 safe declarations of 718 modules at 1b95a1cf.
2. Don't take over the judge without R1 to R4. The standalone demonstration needs a control for each: a lost root, a vanished theorem, a changed statement and a false stock report.
3. Compare the bodies of definitions between versions as well as the text of statements. Across 4.36, 4.37 and 4.38 it is the only sign that an "unchanged" statement still means the same.

Nothing in production was changed by this review, and L13, D29 and the pin stand as they are.
