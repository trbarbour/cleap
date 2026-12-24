# Report: step CA6 (conclusion of the Cubical Agda study)

24 December 2026 · Claude for Timothy Barbour · Question set in [the work streams](../STREAMS.md) · Trace `doc/trace/CA6.md` · No new code or proofs

## 1. Conclusion

**The transformation works in Agda, and its correctness is proved there for a small language. Computational univalence wasn't needed for either. It saved two lines on the smallest example and cost more than it saved on the realistic one.**

We recommend three things:

1. **Stop growing the Agda fragment**, and keep `agda/` as it is, as a checked reference.
2. **Keep Lean as the only production host.** Nothing in the study calls for a change of its foundations.
3. **Take the method of proof to Lean, not the code.** That has begun with step C6 (section 5).

## 2. What was asked, and what was found

| Step | Question | Answer |
| --- | --- | --- |
| [CA1](REPORT-CA1.md) | Can a safe, generated, executable fragment live beside computational univalence? | Yes, in two layers. The core is compiled, and a Cubical development imports it. Full Cubical Agda checks the same core and can't compile it |
| [CA2](REPORT-CA2.md) | What does a source program mean, independently of the runtime? | A judgement about demand. Its derivations are what is counted |
| [CA3](REPORT-CA3.md) | Can source term, program and observer all come from the declaration? | Yes, and a wrong pairing of the same type is refused |
| [CA4A](REPORT-CA4A.md), [CA4B](REPORT-CA4B.md) | Do the generated programs mean what their sources mean? | Yes, proved for all 44 registered declarations, with sharing and demand preserved |
| [CA5](REPORT-CA5.md) | Does univalence make such a proof cheaper to reuse? | Only with many clients of one equivalence. A library lemma without univalence did better |

## 3. Assessment

**Correctness.** For each value, the source derivations and the successful derivations of the generated tree correspond one to one. So no answer is lost, invented, or counted twice. The theorem holds wherever there is a typed translation witness. Each declaration has its own witness, checked by Agda. It isn't proved that the generator always yields a program with one. The core has no postulates and no unchecked termination. What remains trusted is Agda, the reading of a declaration as a source term, and for compiled runs also GHC and a small driver.

**Coverage.** The language has numbers, pairs of numbers, choice, failure, sharing and structural recursion on a number. It has no matching on pairs, accumulators, types with several constructors, higher-order functions, unknowns or constraints. Lean's CLeaP has most of these, so the two aren't comparable in reach.

**Execution.** The compiled core prints the expected answers for all 34 test searches. These searches are tiny, and we measured no run time or memory of compiled programs. The study says nothing about speed.

**Checking time.** It grew with the proofs, not with the generator.

| | CA1 | CA2 | CA3 | CA4A | CA4B | CA5 |
| --- | --- | --- | --- | --- | --- | --- |
| Agda job in CI, one run each | 60 s | 54 s | 81 s | 218 s | 487 s | 427 s |

About half of the full check repeats the core in the other modes and under a deliberately faulty generator. One module of large inductions once needed 7.5 GB, and was divided.

**Proof effort.** The sources are 8,570 lines, comments included.

| Part | Lines |
| --- | --- |
| Generator, runtime, search and their tests (`Kics`) | 1,642 |
| Source meaning (`Meaning`) | 1,643 |
| Link between the two (`Link`) | 3,934 |
| Univalence | 510 |
| Applications, controls and coverage | 841 |

The proofs are thus several times the size of what they are about. Most of that is general and is paid once. A new declaration without recursion usually needs one line, and one with recursion needs its regions named by hand.

**Maintenance.** The toolchain is pinned, and CI runs the Agda job only for changes to `agda/` or to the shared scripts and workflow. If nobody edits it, it costs the Lean work almost nothing. Two debts remain. `Link.Caller`, `Link.Double`, `Reuse` and most of `Link.Component` are a second route to 13 statements. And an upgrade of Agda or its library hasn't been tried.

## 4. What the study says about univalence

- It gives one uniform way to move a client along an equivalence, laws included. Each further client then costs one line, or about three with an equation for what it computes.
- It doesn't supply the equivalence, and doesn't tell whether it is the right one. A swap of two choices is an equivalence too, and it breaks a client that looks at the choice.
- Proving the equivalence was nearly all of the work here.
- Code that uses it can't be compiled, and a moved derivation was stuck even on closed data. The second may be due to the core's builtin equality. We haven't tested a core written with paths.
- The distinction it brings with it is worth keeping without it: **the derivations, the distinct values, and the bare fact that a value exists are three different things**. An absence proof survives the step from the first to the last, and a count doesn't.

The evidence is one large equivalence with two clients, and one small one. It doesn't show that univalence is unhelpful in general.

## 5. What Lean should learn

| Lesson | Evidence | State in Lean |
| --- | --- | --- |
| **Fix one set of decisions, and compare what both sides read under it.** The order of demands then drops out, and recursion needs no stronger law | CA4B | Step [C6](../TASK-C6.md) is told to try it first |
| **State a claim about counts as a one-to-one correspondence.** Maps both ways let a search drop a duplicate unnoticed | CA2 | Proved for the search in step [C5](REPORT-C5.md). C6 takes it back to the source |
| **Name regions of identities and require them to be apart**, in place of fixed places in a supply | CA4A, CA4B | An option in C6 |
| **Keep refutation, exhaustion and an empty list apart.** The order of two demands can change whether a search with fixed fuel is exhausted, though not its derivations | CA5 | Worth a regression test before any change of search order |
| **Test the generator with a fault inside it.** A replay with the same generator repeats the fault, and only an independent meaning finds it | CA4A | For the Lean stream to compare with its own controls |
| **Refuse a repeated call that can choose, unless it is marked fresh.** The host may lose a binding before the generator sees it | CA1 | Not tried. The case to replay is the binding lost in [PR 321](https://github.com/trbarbour/cleap/pull/321), beside an intended pair of fresh choices |

The last two rows, and the test in the fourth, are suggestions to the Lean stream. None has been started here.

## 6. When to reopen the study

- A client appears that needs many transports along one equivalence and doesn't have to run.
- Agda learns to compile Cubical code, or to reduce transport through its builtin equality.
- Lean's own proof of the generator meets a construct for which a small model in Agda would settle the design. Matching on pairs and accumulators would be the first to add.

## 7. Decision for Tim

**May the stream be closed as section 1 proposes?** `agda/` would stay, checked when it changes, and would get no further steps. The alternative is to remove it from the main branch and rely on the history. We prefer to keep it, since Lean's step C6 refers to it and it costs little.
