# Report: step I17B (a constructive reading of Lean 4.37.1's well-founded recursion)

23 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I17B.md` · Trace `doc/trace/I17B.md` · Tools `scripts/conservativity/`

The production pin is still 4.36.0, and nothing in the production build, its audits or its pins has changed.

## 1. The three verdicts

| Question | Verdict |
| --- | --- |
| **Abstract conservativity.** Can recursion through its laws always be replaced by a constructive one? | **Yes.** The reference, its laws and uniqueness are proved in Lean, the reference and the laws with no axiom at all. The step from there to whole derivations is an argument on paper (section 3), and nothing below rests on it |
| **Reconstruction coverage.** Do CLeaP's proofs, as Lean 4.37.1 really elaborates them, survive the replacement? | **Yes, all of them.** 16,640 declarations need `Classical.choice` on 4.37.1 beyond what 4.36.0 allows them. The kernel has checked all of them again without it. Every generated proof and every theorem written by hand keeps its statement |
| **Production eligibility.** Is 4.37.1 ready to become the pin? | **Not yet.** Four findings are open (section 5), the port itself has work left (section 6), and the present audits don't know the new evidence. The decision is Tim's |

**Why it works out so well.** Lean 4.37 changed one definition, `WellFounded.fixF`, from a recursion on the proof of accessibility to a choice from a graph. Only two lemmas beside it see the change. `Acc.rec` still eliminates into data in 4.37.1, so the old definition is still legal Lean, of exactly the same type. Of our proofs, none looks inside.

## 2. What was proved about the operator

`Conservativity/Interface.lean`. The three declarations of `Init/WF.lean` that see how the operator is made are `fixF`, `fixGraph_fixF` and `fixF_eq`. Everything else in the file (`fix`, `fix_eq`, induction) is built from them. So they are the whole interface, and each has a reference realisation of the same type, for all universes, dependent motives, relations and proofs of accessibility.

| Statement | Axioms |
| --- | --- |
| The reference `fixF`, by induction on `Acc`; its two laws; `fix` and its equation | none |
| Any two solutions of the equation agree, neither being assumed to be the reference or the stock operator (`Solves.unique`, `unique_acc`, `Interface.unique`) | `Quot.sound` |
| The graph from which the stock operator chooses has exactly one value at each point, namely the reference's (`graph_iff`) | `Quot.sound` |
| The stock operator equals the reference (`Stock.lean`) | `Classical.choice`, `Quot.sound` |

The last line can't be better: its statement mentions the stock operator. It is kept in a file of its own, and no rebuilt proof uses it. Equal results alone would not certify a client: a client's proof may unfold the stock body, and an equation between the two operators says nothing about that step.

**What is reached.** In the closure of our declarations `Classical.choice` is used directly by `WellFounded.fixF`, `fixGraph_fixF` and `FixGraph.nonempty` (which only the stock `fixF` uses), and by ten others that have nothing to do with recursion: `Classical.*`, instances for `ST` and `IO`, and our two deliberate tests. `fixF` is used by `fix` and the two laws alone. `WellFounded.recursion` and `Acc.rec'` are reached by nothing of ours, so no further symbol was needed. Over the reference even `fixGraph_fixF` falls away, since only the stock body needs it.

## 3. Substitution

**Inside Lean.** A client that uses recursion through the interface is a function of an operator with its laws. `Interface.Client` has one, a dependent countdown whose type depends on the point of recursion, with a theorem that mentions the operator and one that uses it only in the proof. Applied to the reference, both have no axioms. The second has the original statement.

**In general.** Let R be T with the constant and its equation. The constant has no computation rule, so in a derivation it behaves as a variable: replacing it by the closed term of the reference, at each choice of universe levels, preserves typing and conversion, by the usual substitution lemma, in contexts, types, bodies and proofs alike. The equation becomes a theorem of T. A conclusion that doesn't mention the constant is unchanged, and one that does is read over the reference, definitions in it included. This is an argument about the calculus. It isn't a formal proof of the metatheory of Lean's kernel.

**What the stock library is, is more than R:** its operator does have a body, and a proof by `rfl` may use it. So the argument doesn't cover an arbitrary stock proof, and only checking each one does. That is section 4.

## 4. The reconstruction

**Method.** `rebuild` takes the elaborated declarations of the candidate and all that they depend on, Lean's library included. It gives the three interface declarations the reference bodies and sends everything to the kernel again, starting from an environment with nothing in it. **Names are kept**, so there is no translation that could go wrong: each statement is the same expression as before. `verify` then judges the result. It shares no code with `rebuild`, and requires that

1. every constant equals the candidate's in every field, but for those three bodies, and those are the reviewed ones at the unchanged types;
2. every root is there;
3. Lean's own `Environment.replay` accepts all of it from an empty environment;
4. each root uses no axiom beyond its own budget: what it used on 4.36.0, or `propext` and `Quot.sound` if 4.36.0 had no such statement;
5. a generated computation uses no axiom on the **stock** build.

**Scope.** Every declaration of every module that the audit program loads: 103,612 declarations of 718 modules. On 4.36.0 the part under rule R9 comes to 50,590, the number that the audit itself reports, and all 30,210 names that the generators recorded are in it.

| Declarations | Number | Need choice, stock | Need choice, rebuilt | Needed it on 4.36.0 |
| --- | --- | --- | --- | --- |
| Generated computations | 6,382 | 0 | 0 | 0 |
| Generated proofs and instances | 23,959 | 10,609 | 0 | 0 |
| Generated types | 74 | 18 | 0 | 0 |
| Other theorems under R9 | 25,063 | 2,845 | 2 | the same 2 |
| Other definitions, and auxiliary lemmas | 40,600 | 4,608 | 1,662 | the same 1,662 |
| The tools and the audit's self-test, outside R9 | 7,534 | 1,986 | 1,762 | the same 1,762 |
| **Together** | **103,612** | **20,066** | **3,426** | **3,426** |

- **No proof was refused by the kernel, and none is left out.** So no proof of ours, or of Lean's library beneath it, depends on how the stock operator is made.
- **What keeps `Classical.choice` is what had it on 4.36.0**, name for name: code that runs at compile time and uses Lean's own `IO`, and the two deliberate tests. No second path to it appeared.
- **Statements.** 24 statements mention the recursion and are to be read over the reference. They are Lean's own equation lemmas for recursive functions of the tools and of two tests, one auxiliary proof, and three definitions among the tools. No theorem written by hand and nothing generated is among them.
- **Statements across versions.** Between 4.36.0 and 4.37.1 the statements of 1,035 names differ. All but one are lemmas that Lean makes and numbers itself (`f.eq_1`, `match_1_3`, `_simp_1_3`); the other is an auxiliary of a test about how Lean stores recursion. 476 names of 4.36.0 are gone and 7,342 are new, again all Lean's own. No theorem written by hand and nothing generated is among them.
- **Copies.** Lean can make the same equation lemma in several modules, with different proofs, and an environment shows only the first. The production audits have this blind spot too. The 37 further copies that differ were judged by themselves, and all are accepted.

**One example, for a reviewer.** `run.sh example` builds what is needed for eight declarations and judges them, in a little over two minutes on 4 cores: a proof by `omega` (`upperB_holds`), a theorem about the interval closer (`intervalCloser_closes`), four generated proofs about addition, and its two generated computations.

## 5. What is open

The full run ends in failure, as it should until these four findings are decided. It also refuses six declarations of `Cleap.Tests.AuditSelfTest`, which are bad on purpose (computations with an axiom, and their equations). The production audits leave that module out.

| Finding | Cause | What could be done |
| --- | --- | --- |
| `Audit.Registration.userName` and `Cleap.Meta.isGateConst` use `propext`, and used nothing on 4.36.0 | Lean's own `privateToUserName?` now has a proof with `propext` in it. Nothing to do with recursion | Accept it: both are compile-time tools, and no rule gives those a limit. Or write our own version of the function |
| The instances `instBranchTerm` and `instDemandBound` for pairs are pinned at `propext` and `Quot.sound`, and have choice on the stock build | They are definitions that hold proofs. Rebuilt, they are within the pin. The brief judges whatever isn't a proof by the stock build, so I don't count that | Split each into data and proofs, or decide that a definition is judged by what it computes (below) |

**Definitions in general.** On the stock build 844 generated instances and 18 generated types also have choice through proofs inside them. Rebuilt they are within their budgets. The present audit judges both on the stock build, so it refuses them: 828 findings of rule T5 from `#audit_types`, every one by way of `fixF`.

To see whether anything *computes* by choice, `Relevance.lean` follows only what isn't a proof or a type. Of the 5,797 definitions that need choice on the stock build, 80 compute by it and didn't on 4.36.0. All 80 reach it through a sort or a search in a string or a tree of Lean's library, and all are printers, helpers of tests, or tools that run at compile time. None is in the runtime library, the generated code or the standard library of owners. So L13's demand on executable witnesses is met on the stock build, without any appeal to the rebuilt proofs.

## 6. Consequences for the port

The candidate is `main` at 1b95a1cf with `candidate.patch`. It is made to be measured, and isn't a port to be merged.

- **Real changes, few.** `dsimp only` before `split` in seven places of the pair library, and a fold in place of `map₁.toList` in six readers of the environment.
- **1,675 pins of axioms** lose their guard in the candidate. All are checked by the run: 1,647 theorems against their rebuilt proofs, and 28 other constants against the stock build. All agree but the two instances of section 5.
- **Checks that read axioms while a file is compiled change their answer.** The exception to refusal G3 for `List.filter` rests on evidence that has choice on the stock build, so it is withheld, and `List.filter` is refused where 4.36.0 accepts it. `#compare_target` refuses for the same reason. These readers would have to learn about the rebuilt evidence, which doesn't exist yet when they run. **This is the hardest part of an adoption**, and it needs a design decision.
- **Messages that differ for other reasons** haven't been reviewed: a cost of 10 where 9 is pinned (`B7Evidence`), another reason for a refusal (`V10Tests`), hashes and counts of declarations. In the candidate about 76 guards of messages are off, most of them for the axiom's name alone.
- The library `Experiments` doesn't build on 4.37.1. It is in no audit.
- The four comparisons of `doc/TASK-LEAN-4.37.1.md` (semantics, trust, build correctness, cost) are still to be done for a port. This step supplies the second.

## 7. Evidence

| | |
| --- | --- |
| Revision | `1b95a1cffed889c0a1677323b91b0809502ce416` |
| Checker | Lean 4.37.1, `leanprover/lean4:v4.37.1`, x86-64 Linux, the kernel's defaults, no limit on steps |
| `verdict.tsv`, one line per root | SHA-256 `76fc26bd…0bf18e` |
| The certificate, 584 MB | SHA-256 `f079a242…cb05f1` |
| Run | `run.sh full`, 23 December, from a fresh clone, twice, with a build of its own each time. The scope, the graph, the certificate and the verdict came out the same, byte for byte |

Every hash of an input, of the toolchain's programs and of a result is in `scripts/conservativity/evidence/evidence.json`, with the totals. The table with one line per root (axioms on the stock build, rebuilt, and allowed, and whether the statement is the original) is beside it, `verdict.tsv.xz`. The other results are too large for the repository and can be made again.

**What has to be trusted.** Lean 4.37.1's kernel, run twice through two ways in; its reader of compiled files; `verify` with the three reviewed bodies, some 250 lines; and for the list of roots the generators' own records, as in production. `rebuild` needn't be trusted, nor `candidate.patch` beyond what a port would need.

**The controls** of the brief are 24 cases in `ControlsMain.lean`, each with the violation and the name it must give:

| The brief's case | Shown by |
| --- | --- |
| Unaffected constructive proof | `plain`: accepted, no axiom |
| Dependent recursion, arithmetic, generated evidence | `arithmetic`, `halves`, its equation; the same declarations with the stock bodies are refused, which shows the path. Generated evidence: the example of section 4 |
| Choice beside an accepted path, or hidden in the step, an instance or a type | `beside`, `inStep`, `inInstance`, `inType`: each over its budget |
| A client that exposes the stock body, or an unmodelled law | `exposes`, `unmodelled`: refused by the kernel; what rests on them isn't tried, and there is no certificate |
| Altered conclusion or proof, missing root or body, a constant given twice or from elsewhere, stale toolchain, changed interface | A good certificate, damaged in one way each |
| A generated computation that reaches the recursion | `computes`: refused by the stock build, though a proof with the same axioms would pass |

**The audit program itself** agrees. On the stock build `audit --report` counts 55,404 declarations under rule R9, 13,454 of them with `Classical.choice`, and groups them by where the axiom enters. `Scope.lean` finds the same two numbers in 40 seconds instead of about a quarter of an hour, and also writes the graph of all ways to the axiom. The audit's ordinary mode, which prints a path for each finding, hadn't finished after three quarters of an hour, and I stopped it.

**Cost**, 4 cores: the full run took 26 minutes, given a built 4.36.0 tree. 15 of them were the build of the candidate. Rebuilding took 3.5 minutes and 4.5 GB, judging 3 minutes and 4.2 GB.

## 8. How CI could hold this

Proposed only; nothing in CI has changed.

1. **No stored evidence.** After the audit job has built the tree, it runs `Scope`, `rebuild` and `verify` on that tree, for about eight minutes and 5 GB. Evidence made in the same run from the same files can't be stale.
2. **Failing closed.** `all green` requires the verdict's file, for the head's own revision, and a missing root, file or stage is a failure. `candidate.py check` refuses evidence unless the revision, the toolchain's programs, the interface, translator, judge and policy, the sources that were built, and every result file are the ones it names. Its self-test shows this for each, and for a result that is missing.
3. **Budgets are frozen** as a file with name, axioms and statement of each root on 4.36.0 (1.4 MB compressed), since 4.36.0 won't be built any more. A new root gets the policy of L13. A budget changes only by review.
4. **Another toolchain is refused** until the interface has been reviewed again (`reviewedVersion`). The reference needs `Acc.rec` into data. A kernel that forbids it refuses the reference, and the theory T has to be reconsidered (P1).

## 9. What Tim would decide

- **P1. Adoption.** My recommendation: stay on 4.36.0 for now, and accept this as evidence that 4.37.1 is open to us without weakening L13. The cost of moving is section 6, and I know of nothing in 4.37 that our present plans wait for. A second reason: according to the draft brief of PR 368, Lean 4.38 restricts exactly the rule that the reference rests on. I haven't checked that. If so, this evidence would carry us to 4.37.1 and not beyond it, and a move should wait until we know the road after it.
- **P2. If we move:** how the checks that read axioms during compilation get constructive evidence. I would have them ask for the set of axioms *outside the interface*, and leave the verdict to the job of section 8, so that no file is certified without it. That changes what a green file means, so it is a change of design.
- **P3. Definitions that hold proofs:** whether they are judged by what they compute on the stock build and by the rebuilt form for the proofs inside. It would settle two of the four findings, and the 828 of T5.
- **P4. A limit for compile-time tools:** none is written down. The other two findings ask for one, or for a statement that there is none.
