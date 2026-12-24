# CU0 — What would it take to compile univalent transport?

24 December 2026 UTC · Research and design task for Claude Code · [Streams](STREAMS.md) · [Representation questions](NOTE-REPRESENTATION.md)

**Give Tim a build, collaborate or defer recommendation for each approach.** Which representation changes can we execute with today's compiler? What would a wider compiler have to preserve, what is already being worked on, and which missing capability matters to CLeaP?

## Scope and handoff

Claude Code owns `doc/reports/REPORT-CU0.md` and `doc/trace/CU0.md` in a separate worktree from current main. Record the base SHA and source revisions. This is a documentation PR. Read [CA1](reports/REPORT-CA1.md), [CA5](reports/REPORT-CA5.md), the [review](REVIEW-CA5-CA6.md) and [CA7](TASK-CA7.md). CA7 owns the compiled interface experiment. Use its results if available and label outstanding questions. Proceed independently.

Use primary sources and inspect implementations. Temporary local probes are welcome. Include exact commands and small reproducers in the report if used. Distinguish source inspection, published results with assumptions, reproduced behaviour and conjecture. Record access gaps. No changes to the pilot, compiler, toolchain or CI, and no external contact or publication.

## 1. Trace the failure and the missing semantics

Start with the [pin](../agda/toolchain.nix), the [route script](../agda/scripts/check.sh) and [Agda 2.8.0.2's GHC backend](https://github.com/agda/agda/blob/v2.8.0.2/src/full/Agda/Compiler/MAlonzo/Compiler.hs). Compare an identified current upstream revision. Cite immutable file and line links for both.

* Trace the entry-point check and handling of imported full modules. Follow one transport from elaboration through primitive reduction. Follow its explicit counterpart through erasure, lowering to Treeless and GHC emission. Locate the last stage at which the needed information exists. Label hypothetical paths beyond a refusal.
* Explain what may be erased in each supported mode and why. Use identity and negation on Bool, both with the same endpoint types, to refute erasing all paths. Include an input selecting between two explicit equivalences at runtime. Distinguish dynamic choice of map from general computation of an arbitrary path.
* Trace one rule that inspects a family under an interval binder. Explain interval substitution, faces, homogeneous composition, transport and Glue at the point each matters. Include a dependent example and identify the additional obligations for higher constructors and indexed matching. Distinguish a stuck normal form from a backend refusal and a missing optimisation.
* State which costs are demonstrated, which are suspected and what would falsify an alleged impossibility. Removing a guard does not supply a semantics. A closed evaluator does not by itself demonstrate native compilation of an open operation.

## 2. Establish the state of the art

Give a dated evidence table with authors, artifact and version, theory or fragment, actual execution model, guarantees, limitations, recent public activity and relevance. Check the status of upstream issues and follow-on work. Report “no public evidence found” with search scope where appropriate. Separate active work from historical prototypes.

* Read Abel, Danielsson and Vezzosi, [Compiling Programs with Erased Univalence](https://www.cse.chalmers.se/~nad/publications/abel-danielsson-vezzosi-erased-univalence-long.pdf). Identify the assumptions and exact conclusion of the erasure result. Compare [#4701](https://github.com/agda/agda/issues/4701), [#5393](https://github.com/agda/agda/pull/5393), [#6518](https://github.com/agda/agda/pull/6518) and [documented variants](https://agda.readthedocs.io/en/stable/language/cubical.html). Explain runtime equivalences versus runtime Glue.
* Examine [Huber's abstract machine](https://github.com/simhu/cubical) and [Kovács's evaluator](https://github.com/AndrasKovacs/cctt). Identify transferable techniques, differences from Agda's interval theory and evidence about efficiency. Look for newer evaluators, extraction projects and backends.
* Inspect the pinned counterparts of [uaβ and inverse transport](https://agda.github.io/cubical/Cubical.Foundations.Univalence.html). Compare the [SIP, representation independence and univalent parametricity references](NOTE-REPRESENTATION.md#reading-by-question). Explain who selects the map, who proves its laws and what actually runs.

## 3. Compare engineering options on common examples

Compare explicit verified maps, specialisation or proof-producing generation for a restricted fragment, a residual cubical evaluator, and a general backend. For each give supported forms, refusal boundary, trusted code, correctness obligation, engineering skills, prerequisites, likely effort range with assumptions, performance risks, maintenance burden and one decisive test. Say what can remain a library, what needs reflection and what requires compiler cooperation.

Use a fixed path with variable data, a runtime choice between maps, a transported unary operation, a dependent pair carrying a branch witness and an opaque path with no supplied executable map. For the unary operation compare conjugation with a native implementation and account for repeated conversions. For a dependent pair check the second projection in its correct fibre. Explain why a propositional equation cannot simply be installed as a global reduction rule.

Separate finding the intended map from compiling it. Require the swapped encoding to pass invertibility and fail a specified observation. Explain what happens if a direct and a composite conversion disagree. Give an example where a relation or quotient is needed because the representation carries redundant data.

## 4. Decision required in the report

Propose a bounded CU1 experiment with an input read at runtime, explicit forward and inverse conversions, open agreement proofs against univalent transport, an independently determined expected answer, a negative control and a clean build. Identify the smallest additional case that would justify generation over explicit code. State where to stop if no client needs it.

End with separate recommendations for CLeaP and upstream research. List specific unresolved questions for maintainers in an **unsent** note if useful. Put rejected approaches, evidence gaps and any dependency on a particular CA7 result in the trace. A recommendation to defer a full compiler is a valid outcome.
