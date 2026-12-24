# Where type theory meets category theory

24 December 2026 UTC · A reading note on universal properties, univalence and canonical representations in CLeaP

**Why does Boolean conjunction behave like multiplication?** Write false as 0 and true as 1. Then the truth table for “and” is the multiplication table for bits. There are two satisfying explanations of this coincidence. They lead to a practical question for CLeaP. If two implementations give us the same mathematical object, how much of the conversion between them can we derive?

This note develops the argument from pairs to dependent types and search. It ends with proposed experiments and a reading list. The companion [Yoneda note](NOTE-YONEDA.md) takes up the next question. When do all the observations of an object determine the object itself?

## Your observation about category theory

A category has objects, arrows between objects, an identity arrow for each object and an associative way to compose arrows with matching endpoints. Composing with the appropriate identity leaves an arrow unchanged. The objects and arrows can be quite different from one category to another.

Take any partially ordered set. Regard its elements as objects, with exactly one arrow from $x$ to $y$ if $x \le y$, and none otherwise. Reflexivity gives identities and transitivity gives composition. In this category the product of $p$ and $q$ is their greatest lower bound, or **meet**. It is the element $r$ for which

$$
x \le r \quad\Longleftrightarrow\quad x \le p\ \text{and}\ x \le q.
$$

In the truth order, false lies below true. In the bit order, zero lies below one. The increasing bijection carries the meet in the first order to the meet in the second. On bits, minimum happens to equal multiplication. That explains the truth table.

A second explanation starts with finite sets. Their product consists of ordered pairs. If there are $m$ ways to choose the first coordinate and independently $n$ ways to choose the second, there are $mn$ pairs. Interpret false by the empty set and true by a singleton. A pair exists exactly when both coordinates exist, and there is at most one such pair. We recover the same table by counting.

| Category | Product |
| --- | --- |
| Propositions ordered by entailment, up to logical equivalence | Conjunction |
| Bits ordered by $0 < 1$ | Minimum, equal here to multiplication |
| Finite sets and functions | Cartesian product, whose cardinality multiplies |
| Natural numbers ordered by size | Minimum |
| Positive integers ordered by divisibility | Greatest common divisor |

For 6 and 8, the last two answers are 6 and 2. Two finite sets of those sizes give 48 pairs. The arrows matter.

These are **products inside categories**. A *product category* is another construction in which we pair categories, taking pairs of objects and pairs of arrows. We will use products inside a category throughout.

## 1. Two ways of describing a pair

In Agda we can give a construction directly.

```agda
record Pair (A B : Set) : Set where
  constructor pair
  field
    fst : A
    snd : B
```

Now ask what would entitle an entirely different construction to be called a pair. Given objects $A$ and $B$, take an object $P$ with projections $p_1 : P \to A$ and $p_2 : P \to B$. For every $X$ and arrows $f : X \to A$ and $g : X \to B$, require a **unique** arrow $h : X \to P$ with

$$
p_1 \circ h = f \qquad p_2 \circ h = g.
$$

```mermaid
flowchart TD
    X["X"] -->|f| A["A"]
    X -->|g| B["B"]
    X -.->|"unique h"| P["P"]
    P -->|"p₁"| A
    P -->|"p₂"| B
```

This is the universal property of a product. In ordinary programming the solution is to pair the results of applying $f$ and $g$ to the same input. The projection equations explain how the constructor computes. Uniqueness says that any candidate with those projections agrees with the constructed pair.

Why quantify over $X$? A closed test supplies two particular values. A variable context lets us say how to form pairs from values depending on the same input. This will matter when the input is an environment containing a shared choice.

## 2. How uniqueness supplies a conversion

Let $P$ and $Q$ independently satisfy that property for the same $A,B$. Write $q_1,q_2$ for the projections from $Q$. Ask $Q$ to pair the projections of $P$. This constructs the unique $u : P \to Q$ for which

$$
q_1 \circ u = p_1 \qquad q_2 \circ u = p_2.
$$

Reverse the construction to obtain $v : Q \to P$. To prove the round trip, compute just its first projection.

$$
p_1 \circ v \circ u = q_1 \circ u = p_1.
$$

The second projection works the same way. The identity on $P$ has those very projections. Uniqueness therefore gives $v \circ u = \mathrm{id}_P$. Reversing the roles gives the other inverse law.

With a third implementation $R$, the direct and indirect conversions to $R$ have the same projections. Uniqueness gives

$$
u_{QR} \circ u_{PQ} = u_{PR}.
$$

```mermaid
flowchart LR
    P["P"] -->|"compare"| Q["Q"]
    Q -->|"compare"| R["R"]
    P -->|"direct conversion"| R
```

This is **coherence**. If a faster route is added later, we can justify it by checking the projections. There is no need to compare it against every existing route separately.

A constructive detail matters here. To run the conversion we want the pairing operation itself, together with its laws. An existence assertion hidden where programs cannot extract a witness may suffice for mathematics but leave the executable task unfinished.

## 3. Bool and Bit revisited

Turn the product arrows around and we get a coproduct. Let $1$ be the unit type. A Boolean is a choice of one of two labelled copies of $1$.

$$
\mathrm{Bool} \cong 1 + 1.
$$

The injections pick false and true. The universal property says that to give a function from Bool to an arbitrary type $X$ is to give two elements of $X$. The function takes the specified value on each injection. In programming terms this is case analysis.

Suppose Bit supplies its own two injections, zero and one. Instantiate the Boolean case analysis with these two elements of Bit. The resulting function is the unique one preserving the named injections. Reversing the construction supplies the inverse.

| What a bijection must preserve | How many remain? |
| --- | ---: |
| The two bare elements | 2 |
| Complement on both sides | 2 |
| The designated false and zero | 1 |
| The conventional order | 1 |
| The Boolean algebra operations and constants | 1 |
| Both named coproduct injections | 1 |

The swap commutes with complement, so even that apparently meaningful test leaves an ambiguity. Preserving the distinguished bottom element already settles this two-element example. An active-low hardware convention could deliberately give the opposite encoding. Someone must specify the interpretation at the boundary.

This suggests a design for default conversions. Register the structure and the interpretation of its operations. Derive the unique comparison where possible. Where two admissible maps remain observably different, make the choice explicit. [CA5](reports/REPORT-CA5.md) gives a CLeaP example in which swapping two occurrences of zero preserves their count and changes which choice went left.

## 4. Logic, programs and categories

The Curry–Howard correspondence reads constructive proofs as programs. The Curry–Howard–Lambek correspondence adds a categorical reading. Here is the simply typed picture, assuming the indicated categorical structure exists.

| Logic | Type theory | Category theory |
| --- | --- | --- |
| Proposition | Type | Object |
| Deduction from hypotheses | Term in context | Arrow out of a context object |
| Conjunction | Pair | Product |
| Disjunction with a chosen side | Sum | Coproduct |
| Implication | Function type | Exponential |
| Truth | Unit | Terminal object |
| Falsehood | Empty type | Initial object |
| Substitution of deductions | Substitution of terms | Composition |

There is a distinction between remembering a particular proof and keeping only the fact of provability. Passing to an entailment order forgets which deduction we used. That very distinction will reappear in counting answers.

For an example, take currying. In logic we can deduce $C$ from $A$ and $B$ together or deduce from $A$ that $B$ implies $C$. In programming we can pass a pair or pass the arguments one at a time. A cartesian closed category expresses the same relationship as a natural bijection

$$
\operatorname{Hom}(A \times B,C) \cong \operatorname{Hom}(A,C^B).
$$

Here $C^B$ is the object of functions from $B$ to $C$. Evaluation applies such a function to an argument. Currying gives the unique function-valued arrow whose evaluation recovers the original two-argument operation.

This is an **adjunction**. Product with a fixed $B$ on the left of the correspondence matches exponentiation by $B$ on the right. The word *natural* means the correspondence is compatible with changing the surrounding inputs and outputs. The simply typed lambda calculus is an internal language for cartesian closed categories. Extra type formers call for further structure.

## 5. Dependent type theory and families

Fix an element type $A$. A vector type depends on its length. Gather all the fibres into the total space

$$
E = \sum_{n:\mathbb N}\mathrm{Vec}(A,n).
$$

Projection to the first coordinate gives $p:E\to\mathbb N$. The fibre over 3 contains exactly the vectors of length 3 with that index. A section chooses a vector at each length. It must project back to the length supplied.

In the model by families of sets, a context is a set of environments, a dependent type a family over those environments and a term a section. Given a substitution $f:J\to I$ and a family $D$ on $I$, the reindexed family at $j$ is $D(f(j))$. The corresponding operation on total spaces is pullback.

There are two ways to go in the other direction. For a family $E$ over $J$, at each $i$ we can collect a choice of preimage with its data, or require data for every preimage.

$$
(\Sigma_f E)(i) = \sum_{j\in f^{-1}(i)} E(j)
\qquad
(\Pi_f E)(i) = \prod_{j\in f^{-1}(i)} E(j).
$$

The first gives a dependent sum. The second gives a dependent product. If there are no preimages, the sum is empty and the product has one element, the empty assignment. These constructions fit on opposite sides of reindexing.

$$
\Sigma_f \dashv f^* \dashv \Pi_f.
$$

For example, a map from the sum over $i$ to $D(i)$ must handle each possible $j$ over $i$. That is exactly a family of maps from $E(j)$ to $D(f(j))$. This explains the first adjunction. For the second, a map into a product gives one map for each component. Locally cartesian closed categories support this pattern of dependent sums, substitution and dependent products. The set model illustrates the pattern. Modelling intensional identity and higher paths needs further structure.

### A CLeaP fibre

Fix a query. Let $V$ be the answer type and $D(v)$ the derivations that yield $v$. The total space of successful occurrences is

$$
\sum_{v:V} D(v).
$$

Projection forgets the derivation. For a choice between two zeros, two points lie over the same value.

```mermaid
flowchart TD
    L["Left derivation"] --> Z["0"]
    R["Right derivation"] --> Z
```

Keep the whole fibre to count occurrences. Replace each fibre by its propositional truncation to retain the values that occur. Truncate the entire total space to retain mere existence of a result. In the usual set-valued setting the middle construction describes the image of the projection. A proof of absence can survive truncation even when a count cannot.

## 6. Sharing as a categorical construction

Compare two fully demanded computations, using schematic CLeaP notation.

```text
coin = 0 ? 1

(coin, coin)
let x = coin in (x, x)
```

Two independent calls give four pairs. A shared call gives only $(0,0)$ and $(1,1)$. Both expressions have the same result type. How do we express the difference in their occurrences?

For independent occurrences in $A$ and $B$, use $A \times B$. For a shared decision, suppose the two occurrences each report their decision in $D$, via $f:A\to D$ and $g:B\to D$. Retain the compatible pairs.

$$
A \times_D B = \sum_{a:A}\sum_{b:B} (f(a)=g(b)).
$$

```mermaid
flowchart TD
    P["Compatible pairs"] --> A["Occurrences A"]
    P --> B["Occurrences B"]
    A -->|"f"| D["Shared decision D"]
    B -->|"g"| D
```

This is the pullback in the set model. Any two maps from a common context into $A$ and $B$ whose reports agree factor uniquely through it. For two identity reports on the coin labels, only the diagonal pairs remain. With higher types the displayed equality can carry additional path data. If we are counting ordinary occurrences, check that a witness of compatibility cannot introduce extra multiplicity.

There is a catch. A computation may leave a choice undemanded. An empty partial assignment and one recording left are compatible even though they are unequal. Requiring identical final stores would reject a valid combination. Completing every assignment in every possible way would count choices that nobody demanded.

A question for CLeaP is whether compatible partial assignments have a unique least union, and whether using it preserves the occurrence correspondence under changes of environment. [CA4B](reports/REPORT-CA4B.md) gives a starting point through its fixed-decision argument. The simple pullback above explains the fully reported case. Extending it to actual lazy search remains an investigation.

## 7. Canonical representations through initial algebras

A universal property can also explain recursion. Consider the functor $F(X)=1+X$. An algebra for it consists of a carrier $N$, a point $z$ and a successor operation $s:N\to N$. A homomorphism preserves the point and commutes with the operation.

The natural numbers are an **initial algebra** for this functor in sets. For every target algebra $(A,a,t)$ there is exactly one homomorphism $h:\mathbb N\to A$.

$$
h(0)=a \qquad h(n+1)=t(h(n)).
$$

This is iteration. Existence gives us the program. Uniqueness supplies a way to prove that two programs agree by checking the same equations. Dependent induction is a stronger-looking principle about families of properties. One should specify the relevant induction or initiality theorem in the chosen type theory.

Take Peano and binary natural numbers. Suppose we establish initiality for both, with a canonical binary representation. Each gives a unique homomorphism into the other. Their round trips preserve zero and successor. The identities do too. Initiality proves the round trips are identities. Recursion equations can then establish preservation of addition and multiplication.

The qualification about canonical numerals matters. Allowing arbitrary leading zeros gives several raw representations of zero. A decoder can forget those zeros, but an encoder cannot restore which spelling it saw. An invariant, a quotient or a weaker round trip is required.

| Object | Characterisation to investigate |
| --- | --- |
| Natural numbers | Initial algebra for $1+X$ |
| Lists over $A$ | Initial algebra for $1+A \times X$ |
| Binary trees with leaves in $A$ | Initial algebra for $A+X \times X$ |
| Finite sequences | Free monoid on $A$ |
| Finite multisets | Free commutative monoid on $A$ |
| Finite subsets | Free join-semilattice with bottom on $A$ |

A free structure is generated by the supplied elements subject to the stated laws. A chosen interpretation of the generators into any other such structure extends uniquely to a homomorphism. This is why a list can have both a recursion principle and a universal property for folding.

## 8. What does a search observer forget?

Suppose a finite search has completed. Give each answer a score in a monoid, a type with an associative operation and a unit. There is a unique score for lists that respects the empty list, singleton scores and concatenation. It is the familiar fold.

What laws does the score respect? Concatenating labels records order. Adding one for each success counts occurrences. Taking the union of singleton sets records distinct values.

| Observation | Laws of combination | A change it can detect |
| --- | --- | --- |
| Ordered enumeration | Associativity and a unit | Reordering unequal answers |
| Bag of answers | Also commutativity | Dropping a duplicate |
| Set of answers | Also idempotence | Losing the last occurrence of a value |
| Mere success | Collapse every singleton to true and combine by disjunction | Losing the last success |

```mermaid
flowchart TD
    L["List of answers"] -->|"Forget order"| M["Bag of answers"]
    M -->|"Forget multiplicity"| S["Finite set of answers"]
    S -->|"Forget which values"| P["Mere existence"]
```

Each downward map has a simple justification. For example, the target bag already supports an associative operation with a unit. The list property therefore supplies the unique map preserving combination and singleton answers. A map in the other direction could choose a sorting convention. It cannot reconstruct the original order.

For constructive implementations the representation of finite subsets and the computation of membership may require additional hypotheses such as decidable equality. Keep these requirements local to the operations that need them.

For incomplete search, even a reordering that preserves the eventual bag can change the bag seen at a fixed budget. Two empty lists can carry different information when one run was exhausted and the other was cut. [CA8](TASK-CA8.md) turns this distinction into an acceptance test. Fairness, divergence and the meaning of residual answers need their own contracts.

## 9. Where univalence enters

The preceding proofs of uniqueness can be expressed using explicit maps and laws. What extra facility does univalence supply?

Package a carrier with its structure.

$$
\mathrm{Rep}=\sum_{A:\mathcal U}\mathrm{Structure}(A).
$$

For suitable structures, the **Structure Identity Principle** (SIP) relates paths between structured objects to equivalences preserving that structure.

$$
(P=Q)\simeq\mathrm{StructuredEquiv}(P,Q).
$$

We must establish this comparison for the chosen notion of structure. It does not hold by declaration for every proposed relation.

Now suppose a universal property gives a distinguished structured equivalence together with a path from it to every other admissible one. In the terminology of homotopy type theory, the type of comparisons is **contractible**.

$$
\operatorname{isContr}(T)=\sum_{t:T}\prod_{u:T}(t=u).
$$

Since equivalences preserve contractibility, the displayed SIP comparison makes the identity type between these two structured objects contractible too. We obtain a canonical path and can transport dependent constructions along it.

One can see why both ingredients matter. A bare two-element set has a symmetry. Univalence represents that symmetry by a path. The labelled coproduct supplies extra structure that excludes it. In a higher setting, formulate uniqueness for the whole space of admissible comparisons, including coherence data. Pointwise equality of the underlying functions may leave other data unresolved.

### What would run?

Given an equivalence with forward map $e$, transport along its univalent path agrees propositionally with applying $e$. This gives a comparison theorem for an explicit implementation. A transported unary operation can be implemented by converting back, running the old operation and converting forward.

For a binary successor, repeatedly decoding to Peano and encoding again can cost far more than incrementing the binary numeral directly. Prove that increment after encoding agrees with encoding after successor. This commuting equation justifies the native operation and lets us use the simpler representation to reason about it.

The [compiler assessment](reports/REPORT-CU0.md) and [independent review](REVIEW-CA7-CU0.md) distinguish mathematical transport, reduction in the checker, erasure and compiled execution. The reported Cubical consistency and erasure problems make independent core proofs especially important. A mathematical account of why transport should work does not establish the correctness of a particular compiler.

## 10. Redundant representations and quotients

Consider a first-match association list.

```text
[(x, 1), (y, 2)]
[(y, 2), (x, 1)]
[(x, 1), (x, 7), (y, 2)]
```

All three return the same answers to lookup. If a public operation can pop the first binding of $x$, the last list can reveal 7. We cannot decide whether the lists are interchangeable until we know the interface.

Four approaches are useful.

1. **Canonical forms.** Restrict to sorted lists with distinct keys if the ordering and invariant are justified.
2. **Quotients.** Identify lists with the same lookup behaviour. Prove that every public operation respects this equivalence before defining it on the quotient.
3. **Relations.** Relate a list and a map when lookup agrees. Show that empty states are related and that each public operation preserves the relation and produces corresponding results. An induction then covers clients built from those operations.
4. **Refinement.** Map concrete states to an abstract model and state which behaviours a concrete implementation is allowed to produce. Use a directed obligation when the client needs only one implication.

With a finite key enumeration, we can construct a table and rebuild a canonical list. One round trip on arbitrary lists gives observational equality. Demanding literal equality would make the specification false. More generally, forming a quotient supplies no automatic executable choice of representatives.

The paper by Angiuli, Cavallo, Mörtberg and Zeuner in §13 develops the connection between relations, quotients and univalence in Cubical Agda.

## 11. Architectural principles for CLeaP

```mermaid
flowchart TD
    S["Mathematical specification"] --> O["Operations and client observations"]
    O --> A["Representation A"]
    O --> B["Representation B"]
    A --> R["Comparison with checked laws"]
    B --> R
    R --> T["Reuse of proofs and dependent clients"]
    R --> E["Justification of optimised operations"]
```

1. **Describe the object independently of its storage.** Give the universal property when it faithfully expresses the intended behaviour.
2. **Specify the structure that comparisons preserve.** Name one wrong but invertible conversion and the observation that catches it.
3. **Prove coherence.** Check identity and composition. Explain what is unique and at what level of equality.
4. **Describe information loss.** Distinguish a reversible conversion from a quotient, truncation, refinement or approximation.
5. **Keep representations independent.** Allow proofs and efficient programs to use different representations with a checked relationship between them.
6. **Allow optimisation.** Verify a fast native operation against the abstract one. Measure its cost separately.
7. **Use the weakest sufficient assumptions.** If a short uniqueness argument settles the issue, use it. Ask what dependent client gains from a structured path before adding that machinery.

These are design questions for the [architecture guide](ARCHITECTURE.md) and [representation investigation](NOTE-REPRESENTATION.md). They do not commit CLeaP to one categorical model, one host or a global registry of implicit conversions.

## 12. Five experiments worth trying

| Experiment | What to establish | What should go wrong in the control? |
| --- | --- | --- |
| Bool and Bit | Named injections determine the comparison | Swapping the tags passes invertibility but fails a branch observation |
| Peano and binary naturals | Initiality fixes conversion and recursive laws justify native arithmetic | Redundant spellings prevent a raw round trip |
| Lists, bags and sets | Universal properties explain the maps between observations | Deduplication breaks a bag count |
| Independent and shared choice | Model compatible occurrences and preserve partial demand | Completing an unused decision invents multiplicity |
| Constraint stores | Preserve joint models, aliases and residual variables | Preserving each projection separately admits a spurious pair |

For the last example, take the constraint $x=y+1$ on natural numbers. Replacing $y$ on the right by an independent fresh variable leaves each coordinate's range unchanged. It admits $(1,7)$, which the original relation forbids. Universal properties only help once we choose observations strong enough to capture the relationship we care about.

A useful comparison between Lean and Cubical Agda would hold the examples and controls fixed. Record what had to be specified by hand, what followed by uniqueness, what transported, what compiled and what a second client could reuse. These questions are more informative than a single line count.

## 13. Suggested reading

1. Tom Leinster, [Basic Category Theory](https://arxiv.org/abs/1612.09375). Start with the examples of categories and the chapters on adjunctions and limits. Return to chapter 4 for Yoneda.
2. Steve Awodey, [Dependent Type Theory](https://awodey.github.io/typetheory/notes/typetheory.pdf). Look for the interpretation of substitution by pullback and the adjoints to reindexing.
3. [Homotopy Type Theory: Univalent Foundations of Mathematics](https://homotopytypetheory.org/book/). Chapters 2 and 3 develop paths and truncation. Chapters 5, 6 and 9 treat induction, higher inductive types and categories.
4. [Cubical.Foundations.SIP](https://agda.github.io/cubical/Cubical.Foundations.SIP.html). Compare the exact hypotheses for structured identity with the two-element example above.
5. Angiuli, Cavallo, Mörtberg and Zeuner, [Internalizing Representation Independence with Univalence](https://arxiv.org/abs/2009.05547), with its [Agda formalisation](https://agda.github.io/cubical/Cubical.Papers.RepresentationIndependence.html). Read this with the shadowed-binding example in mind.

Continue with [Yoneda, observable behaviour and changes of representation](NOTE-YONEDA.md). The product comparison in §2 came from applying a universal property to a pair of projections. Yoneda explains why, in much greater generality, an entire family of coherent answers can be recovered from the answer to one generic question.
