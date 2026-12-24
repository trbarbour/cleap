# Which change of representation is correct?

24 December 2026 UTC · Lean design guidance and architectural recommendation for [CA9 and CU2](STREAMS.md) · [Architecture §3](ARCHITECTURE.md#3-decide-what-equality-a-client-can-observe)

**Investigate structured univalence as a way to specify interchangeable implementations.** The test is whether a client theorem survives a change of representation and a plausible wrong implementation fails for an intelligible reason. Try this first on choice observations and then on a store with redundant representations. Keep both hosts free to express the same contract differently.

## Why does “and” look like multiplication?

Write false as 0 and true as 1. The equation

$$b(p \land q) = b(p)\,b(q)$$

has a categorical explanation. Regard an ordered set as a category with one arrow from $x$ to $y$ when $x \le y$ and none otherwise. A product of $p$ and $q$ is an object $r$ with projections to both, such that every other pair of arrows from one object factors uniquely through $r$. In this category the condition reads

$$x \le r \quad\Longleftrightarrow\quad x \le p \text{ and } x \le q.$$

So a product is a greatest lower bound. In the truth order it is conjunction. In $0 < 1$ it is minimum, which on bits is exactly multiplication. The increasing bijection preserves this universal property. Swapping the bits reverses the order. It still commutes with negation, so a test for negation alone would miss the error. Preserving the bottom element already suffices for this two-element bijection.

These are **products inside categories**. A *product category* pairs two categories, with objects and arrows taken componentwise. There is another sense in which multiplication comes from a product. In finite sets, a product consists of pairs and its cardinality is the product of the cardinalities. Restrict to the empty set and a singleton and the same truth table reappears. On all natural numbers ordered by size, the product of 2 and 3 is 2, whereas two times three is 6. The arrows determine the answer.

A useful warning for CLeaP follows from counting. Two independent, fully demanded coins give four pairs of occurrences. Sharing one coin gives two diagonal pairs. A product of result **types** alone says nothing about independence of the choices that produced them. With a fixed shared decision, compatible pairs can be described by a pullback over that decision. With partial decisions one must first say what compatibility means. Equality of complete stores can impose spurious demands.

## Where type theory meets category theory

A pair can be specified by how to construct and observe it. In types, a function into a pair corresponds to a pair of functions with the same domain. Pairing gives one direction and composition with the projections gives the other. The inverse laws are the familiar rules for taking apart a constructed pair and reconstructing a pair from its projections. That is the product universal property written as a programming interface.

In a standard interpretation by families of sets the dictionary continues.

| Type theory | Categorical reading | Question for CLeaP |
| --- | --- | --- |
| Context and substitution | Object and arrow between contexts | Does renaming preserve the binding of a shared choice? |
| A type depending on a context | Family over the context, represented by a projection to it | Which answers belong to this environment? |
| Term in context | Section of the projection | Does the witness live over the right answer? |
| Substitution into a dependent type | Reindexing by pullback | Does conversion commute with changing the environment? |
| Dependent sum and product | Left and right adjoints to reindexing | Do we supply a witness together with data, or a result for every input? |

For example, for $f : J \to I$ and a family $D$ on $I$, reindexing gives $D(f(j))$ at $j$. The dependent sum along $f$ collects a choice of preimage and its data. The dependent product supplies data for every preimage. In symbols, $\Sigma_f \dashv f^* \dashv \Pi_f$. Keeping the witness in a sum is exactly what allows two derivations of the same answer to remain distinguishable. Truncating each fibre changes the question to whether it is inhabited.

This set interpretation illustrates dependency. HoTT also retains paths between terms and paths between paths. In a univalent universe, the canonical map from identity of types to equivalence is itself an equivalence. For a suitable notion of structure the **Structure Identity Principle** (SIP) extends the comparison to structured objects and structure-preserving equivalences. Establish that the proposed structure satisfies the principle. It gives no preference among several valid automorphisms.

A universal property gives uniqueness up to the unique isomorphism respecting the specified cone in an ordinary category. For a proposed default conversion, ask separately whether the type of admissible conversions is contractible, or whether all admissible conversions at least agree on the chosen observations. Merely having an inverse does not settle either question.

## Canonical maps in Lean

The following arguments use functions and equations under [L21](DESIGN.md). They are design arguments. The cited C6 inverse laws already exist in Lean. The general constructions below do not introduce a library or an instance search procedure.

### A product determines its comparison map

Fix types `A` and `B`. A representation `P` has projections `p₁ : P → A` and `p₂ : P → B`. For every `X`, `f : X → A` and `g : X → B`, supply a function `pairP f g : X → P` and prove three laws pointwise.

1. Its first projection is `f`.
2. Its second projection is `g`.
3. Every `h : X → P` with those projections agrees with `pairP f g` on every input.

In Lean, one can implement the first two laws by the constructor equations and the third by reconstruction of a value from its fields. Conversely, take `X = P` with the two projections. Uniqueness gives reconstruction because the identity also has those projections. This is the sense in which the type-theoretic introduction, computation and uniqueness rules express a universal property.

For a second representation `Q` satisfying the same specification, define `cPQ = pairQ p₁ p₂`. The reverse comparison uses `pairP q₁ q₂`. To review a new route, check these equations.

| Candidates with the same domain and codomain | Projections of both | Conclusion by uniqueness in the destination |
| --- | --- | --- |
| `cQP ∘ cPQ` and `id` on `P` | `p₁`, `p₂` | First round trip |
| `cPQ ∘ cQP` and `id` on `Q` | `q₁`, `q₂` | Second round trip |
| `cQR ∘ cPQ` and `cPR` | `p₁`, `p₂` | Direct and composite conversions agree |
| `pairP f g ∘ u` and `pairP (f ∘ u) (g ∘ u)` | `f ∘ u`, `g ∘ u` | Changing the input context commutes with pairing |

This uniqueness concerns maps preserving the **named** projections. When `A = B`, swapping the fields is invertible and fails the first law on unequal fields. If the representation includes a cache ignored by both projections, two raw outputs may satisfy the same equations. Restrict to a canonical invariant or conclude just equality on observations. For lifted pairs [G17](reports/REPORT-G17.md) establishes particular valuation laws. Applying the table to computations would additionally require a suitable pairing operation and uniqueness at the claimed observation. Rebuilding a pair from two independently evaluated projections can destroy correlation. Test a single choice between `(0,0)` and `(1,1)` and reject either mixed answer.

### A concrete uniqueness argument from C6

Fix a closed term `e`, value `v`, level and C6 translation. Let `T` be its valid alternative lists for `v`, and `D` the corresponding target derivations. [TraceCount](../Cleap/Bridge/TraceCount.lean) supplies `read = toTrace : D → T` and `build = toDerivation : T → D`. Fixing the reader is essential.

Suppose another implementation `f : T → D` satisfies `read (f t) = t` for every valid trace. Then

```text
f t = build (read (f t)) = build t
```

The first equality uses `toDerivation_toTrace` backwards. The second uses the proposed implementation's law. Existence follows from `toTrace_toDerivation`. Thus a section of this reader exists and is unique. More generally every `u : X → T` factors uniquely through `read` by `build ∘ u`. This is a consequence of the inverse laws for this fixed reader. Choosing another reader could permute occurrences of the same value.

The proof compares maps into the **same** target fibre. A different generator may attach those alternatives to different source places. Check `events_places` against the independently specified places and relate the two target fibres before applying the argument. The C6 mutant with eight equal results and eight matching alternative lists explains why this qualification matters.

### Forgetting information has a different universal property

Take finite lists of answers and identify lists with the same members, as in D24's `MemSet`. A function on lists descends to this quotient exactly when it takes equal values on every related pair. Its factor on the quotient is unique because every class has a representative. In Lean use the quotient eliminator with the respectfulness proof, then quotient induction for uniqueness. No function selecting representatives is required.

[The Lean implementation](../KicsLean/Capsule.lean) uses `Quotient.lift` for membership and proves `MemSet.observe_dup` for every observer. Length fails on `[x]` and `[x,x]`. Length does descend through the finer permutation quotient used for bags. Forgetting a bag to a membership set is therefore well defined, and the multiplicity of a member cannot be recovered through that map in general. Apply the same test to a store before promising a canonical representation change. Lookup factors through lookup equality. Raw list length fails on a shadowed binding. To identify the quotient with a particular table type, also show that every valid table is realised and that equal observations determine the table.

## Proposed investigation

### 1. A reversible change with a wrong symmetry

Begin with the two Boolean encodings. Then reuse [CA5's two occurrences of zero](../agda/src/Univalence/Occurrences.agda). Fix the left predicate on each side independently. Compare three clients.

| Client | Required evidence | Effect of swapping the two occurrences |
| --- | --- | --- |
| Number of occurrences | Bijection of fibres | The number survives. A chosen enumeration can change. |
| Which branch ran | Preservation of the independently specified label, allowing a declared renaming of identities | Fails with fixed labels |
| Did a value occur? | Implications in both directions on mere existence | Survives even the collapse to one occurrence |

Use [Orders](../agda/src/Orders.agda) for a positive change of demand order. Check the lookup law on general inputs under the stated hypotheses. Keep its zero-fuel cut versus exhaustion as a counterexample to extending the contract. Compare an explicit commuting square with a structured path and report which client obligations each discharges.

### 2. A redundant representation

Model a finite store by association lists with first-match lookup and by a canonical finite map. For a finite decidable key domain a table of optional values suffices. Relate them by lookup at every key. Two lists with different shadowed bindings may denote the same table. Normalising and expanding need only recover an observationally equal list.

Prove agreement for empty, lookup and update. Relate stores before each operation and show the observations agree and successor stores remain related. Derive agreement for clients built from that interface by induction on their operations or a suitable abstraction theorem. Test an update that appends a new value behind an existing one. Also expose raw list length to show exactly where the interface theorem ends.

Compare a direct relation with an equivalence on canonical representatives or an appropriate set quotient. For a quotient prove that the operations respect the relation. Explain how to execute without assuming a choice of representatives. An arbitrary list-to-table bijection would be irrelevant unless it preserved lookup. Keep a later constraint-store application separate until the observations include joint models, aliasing and residual variables.

### 3. Defaults and executable evidence

For CU2, register a named relationship together with its invariant and laws. Derive a product conversion and compare a direct route with a composite on open inputs. Test identity, composition, a conflicting route and a local explicit override. Show that an extra registration cannot silently change an accepted program. Refuse unresolved ambiguity and identify the competing maps. A deterministic search order alone gives no coherence theorem.

In each case compare the executable map with the specification on arbitrary valid inputs. Measure the cost of conversions separately from proof reuse. Conjugating an algorithm through an equivalence may repeatedly rebuild a large value. Where performance matters, verify the native operation by a commuting square instead.

## What would justify adoption?

Return the interface, preserved observations, counterexamples, proof and execution costs, and a second client that uses the result. Identify where the abstraction saved a repeated argument or prevented an error. Prefer a local relation if it already serves both clients. Recommend a shared principle only with evidence across examples. Lean can express these obligations with explicit relations and laws under its present foundations. A common implementation, global instance registry and new foundational assumptions are outside this recommendation.

## Reading by question

* For universal properties see Leinster, [Basic Category Theory](https://arxiv.org/abs/1612.09375), chapter 5. For substitution and adjoints see Awodey, [Dependent Type Theory](https://awodey.github.io/typetheory/notes/typetheory.pdf), on locally cartesian closed categories.
* For structured identity see [Cubical.Foundations.SIP](https://agda.github.io/cubical/Cubical.Foundations.SIP.html). For redundant representations see Angiuli, Cavallo, Mörtberg and Zeuner, [Internalizing Representation Independence with Univalence](https://arxiv.org/abs/2009.05547) and the [Agda formalisation](https://agda.github.io/cubical/Cubical.Papers.RepresentationIndependence.html).
* For inference of relationships see Tabareau, Tanter and Sozeau, [The Marriage of Univalence and Parametricity](https://pleiad.cl/papers/2021/tabareauAl-jacm2021.pdf). Compare its automation with the ambiguity and coherence tests above.
