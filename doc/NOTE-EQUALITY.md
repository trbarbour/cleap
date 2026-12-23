# When are two proofs the same?

23 December 2026 · Foundations discussion · [Work streams](STREAMS.md) · [Design, especially L13](DESIGN.md)

CLeaP asks two questions about a proof. Can a client substitute it for another proof of the same proposition? Which assumptions did this particular derivation use? Lean can answer the first question with an unconditional yes while our audit gives the two derivations different verdicts. The distinction matters both to [constructive replay](NOTE-WF-UPSTREAM.md) and to the [Cubical Agda study](TASK-CA1.md).

## What does “definitional” mean?

Consider a variable `n : Nat`. Lean accepts `n + 0 = n` by reflexivity because addition recurses on its second argument. With the arguments reversed, `0 + n = n` is equally true, but reduction gets stuck on the variable. We need a theorem, proved for example by induction. A different definition of addition could reverse the two roles without changing arithmetic.

| Question | Kind of equality | What establishes it? |
| --- | --- | --- |
| Are these the same written expressions? | Syntactic | Compare the expressions at a specified level of representation. |
| May the type checker treat these terms as interchangeable? | Definitional or judgemental, written `a ≡ b` | The conversion rules of the theory, including reduction and Lean's proof irrelevance. |
| Can we exhibit an identification of these terms? | Propositional equality, written `a = b` in Lean | Supply a term `p : a = b`. In intensional type theory this is an inhabitant of an identity type. |

“Judgemental” is helpful because the rules extend beyond unfolding definitions. The judgement that two terms are convertible belongs to the language in which we describe the type theory. We can give a derivation of that judgement on paper. It supplies no extra inhabitant of the identity type *inside* the theory.

This is why dropping the adjective from “definitional equality does not constitute an additional identity proof” loses the point. Given convertible endpoints we can use reflexivity to supply an identity proof. Conversely, a variable `h : x = y` lets us rewrite or transport along `h`. Lean does not infer from that hypothesis alone that `x` and `y` are convertible. Such an inference is called **equality reflection**.

## Does proof irrelevance conflict with UIP?

Suppose `p q : P` for `P : Prop`. The terms might be a long induction and a short appeal to a library theorem. Lean's conversion rules identify them simply because they prove the same proposition. Now specialise `P` to `x = y`. This gives **uniqueness of identity proofs** (UIP) immediately, since Lean's `Eq` always takes values in `Prop`.

```lean
universe u

example (P : Prop) (p q : P) : p = q := rfl

example {A : Sort u} {x y : A} (p q : x = y) : p = q := rfl

example (P : Prop) (p q : P) (r s : p = q) : r = s := rfl
```

The last example answers the question “Could there be some *other* equality between those proofs?” We can write different terms `r` and `s`, but they too prove a single proposition. The reasoning repeats at every higher level. In particular every loop `p : x = x` equals reflexivity, the usual loop formulation of axiom K. Neither Choice nor excluded middle is needed here.

UIP alone says that any two identity proofs are propositionally equal. It gives no general conversion rule for arbitrary proofs. Lean has both a wider scope (every proposition) and a stronger form of identification (judgemental).

## Is Lean extensional?

The observation that two proofs differ intensionally yet agree extensionally captures something important. Euclid's and Euler's arguments for infinitely many primes have different mathematical content. If formalised with the same conclusion in Lean's `Prop`, both establish exactly what a client asking only for that proposition requires. A historian of proofs or an axiom auditor asks for more.

“Different constructions” is clearer here than “intensionally unequal”. Even intensional type theories identify many syntactically different expressions by computation. And “same extension” needs an observation in mind. Two procedures for producing a prime above a bound may satisfy the same specification while returning different primes. They need not be extensionally equal as functions.

Lean retains the distinction between judgemental and propositional equality. It also supports several specific extensional principles.

* **Function extensionality** turns pointwise equality into an equality of functions. Lean derives `funext` using quotients. Arbitrary pointwise proofs do not make the functions convertible.
* **Propositional extensionality** turns `P ↔ Q` into `P = Q` via `propext`. This compares two propositions. Proof irrelevance compares proofs of one proposition.
* **Proof irrelevance** is built into conversion. It does not equate arbitrary data satisfying the same predicate.

These distinctions explain why calling Lean simply “extensional” would obscure the feature we care about.

## If the proofs are equal, why can't we extract the same solution?

Consider two ways to prove a deliberately uninteresting existential. The second uses Choice unnecessarily so that the difference in provenance is easy to see. This is an illustration outside CLeaP's verified core.

```lean
theorem directWitness : ∃ n : Nat, n = n :=
  ⟨0, rfl⟩

theorem chosenWitness : ∃ n : Nat, n = n :=
  ⟨Classical.choice (show Nonempty Nat from ⟨0⟩), rfl⟩

example : directWitness = chosenWitness := rfl

#print axioms directWitness
#print axioms chosenWitness
```

The first derivation needs no axiom. The second mentions `Classical.choice`. Reflexivity compares their proofs without rewriting either declaration's stored body. An auditor can follow those bodies and recover different dependencies.

There is a sharper reason to restrict extraction. Even two **constructive** proofs could use different witnesses. Imagine a general operation that reads the witness out of a proof of `∃ n : Nat, True` and returns the particular number used to construct that proof. Applied to `⟨0, trivial⟩` it would give 0 and applied to `⟨1, trivial⟩` it would give 1. Proof irrelevance makes the inputs equal, so congruence would force `0 = 1`. Even Choice cannot provide an extractor with both computation rules.

A decision procedure may independently find a witness. A constructive proof of existence may also have a computational counterpart worth exposing. When a client needs the actual number, return data such as `{n : Nat // P n}`. The first projection is available to the client, and proof irrelevance identifies only the certificates for a fixed number. This is the rationale for L13's visible witnesses.

## What HoTT changes

Homotopy type theory keeps the distinction between judgemental equality and an internal identity type. Its distinctive move here is to ask **what structure the identities of a particular type carry**. Write `x = y` in this section for a HoTT identity type, which need not be a mere proposition.

```text
isProp(A) = (x y : A) → (x = y)
isSet(A)  = (x y : A) → isProp(x = y)
```

A mere proposition may be empty. When inhabited, any two inhabitants are equal. A set may have many elements, but any two identifications of the same endpoints are equal. Thus UIP holds for sets. For a 1-type, the identity types are sets, and there can be several distinct paths between the same endpoints. This hierarchy continues. Even for a mere proposition the supplied equality need not be judgemental.

**Why universal UIP conflicts with univalence.** The two-element type has at least two self-equivalences, the identity and the swap. Univalence makes the canonical map from identities of types to equivalences itself an equivalence. The two self-equivalences therefore give two paths from the two-element type to itself in the universe. If those paths were equal, their actions on the first element would agree. One fixes it and one moves it. The two-element type is a set, yet the universe containing it cannot be a set under these assumptions. There is no contradiction in HoTT. The paths in question live in the universe.

Univalence lets us transport a property of types along an equivalence. For structured objects we must still show that the correspondence respects the relevant operations. A bijection of carriers alone says little about demand, allocation or search order. Ordinary Agda without K can express developments conditional on univalence. Cubical Agda supplies computational univalence. [CA1](TASK-CA1.md) asks what that buys us compared with applying an explicit conversion, and tests compiled execution separately from type-level computation.

## Which distinctions should CLeaP preserve?

Let `D(q, a)` be the type of successful derivations returning answer `a` for query `q`. For two independent occurrences of `coin`, each returning 0 or 1, the sum 1 arises from both (0,1) and (1,0). For a single shared coin added to itself, neither derivation is possible.

| Client question | Information to retain |
| --- | --- |
| How did this occurrence of 1 arise? | A derivation with the choices and evidence needed to replay it. |
| Is 1 an answer at all? | Mere existence of a derivation in `D(q, 1)`. |
| Which distinct answers occur? | A membership predicate on the answer type, with an explicit equality on answers. |
| How often does 1 occur? | A definition of distinct derivations and an enumeration or counting argument. Repeated visits across fuel rounds need separate treatment. |
| Can I display a solution? | An answer together with the required evidence, available as data. |

In HoTT the propositional truncation `‖D‖` retains mere existence. A map from `D` to the empty type extends to `‖D‖` because the empty type is a mere proposition. Conversely a refutation of `‖D‖` refutes `D` by composition with the truncation map. Neither direction automatically supplies the particular explanation format a user might request. A solver can return a checkable certificate separately. Running out of search budget proves neither negation.

## Why the Lean recursion change matters

In older Lean, computation over an accessibility proof could depend on seeing a constructor. An abstract proof and a constructor-headed proof could be judgementally equal by proof irrelevance while exposing different opportunities for reduction. This tension concerns the implementation of conversion. It does not mean the proofs justify different mathematical answers.

The [kernel renovation](https://github.com/leanprover/lean4/issues/14977) aims to avoid reducing proofs during type checking. [Lean 4.37](https://github.com/leanprover/lean4/pull/14892) changed the logical implementation of well-founded recursion to use Choice. [The 4.38 kernel change](https://github.com/leanprover/lean4/pull/13851) restricts the old elimination into data. Removing a reduction rule and choosing a classical implementation are separate decisions.

For CLeaP, proof irrelevance cannot certify that an assumption was dispensable. [I17B](reports/REPORT-I17B.md) reports what happened when actual proofs were reconstructed against a constructive implementation. Keep the stock axiom report, check the reconstructed proof and compare the conclusions. A successful replay in a kernel allowing the earlier accessibility rule leaves open whether the restricted kernel alone suffices. That is the [question for maintainers](NOTE-WF-UPSTREAM.md).

## Further reading

* Lean reference on [propositions](https://lean-lang.org/doc/reference/latest/The-Type-System/Propositions/) and [propositional equality](https://lean-lang.org/doc/reference/latest/Basic-Propositions/Propositional-Equality/), including UIP and K.
* *Theorem Proving in Lean 4*, [Axioms and Computation](https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/).
* [*Homotopy Type Theory*](https://homotopytypetheory.org/book/), §§1.1 and 1.12 on judgements and identity types, §2.10 on univalence, and §§3.1–3.3 and 3.7 on sets, propositions and truncation.
* [Cubical Agda manual](https://agda.readthedocs.io/en/latest/language/cubical.html) on paths, Glue and computational univalence.
