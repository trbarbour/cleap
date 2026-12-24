# Yoneda, observable behaviour and changes of representation

24 December 2026 UTC · Reading note for CLeaP · [Representation principles](NOTE-REPRESENTATION.md) · [CA7 and CU0 review](REVIEW-CA7-CU0.md)

Suppose we replace the representation of a choice. Every client that could inspect the old choice can still get an answer. What would convince us that all those answers describe **one and the same new choice**?

The Yoneda lemma gives a remarkably economical answer in a precise setting. If the answers respect every permitted change of result, and we have the full family of observations described below, we can recover the new choice by asking one particular question. We can also prove that it accounts for every other answer.

That last qualification about the family of observations is where much of the design work in CLeaP lies.

## 1. A selector that knows nothing about the result type

Here is the essential example from [CA7's choice interface](https://github.com/trbarbour/cleap/blob/13124f167cc97ac5a6ad134d20bf3634300865f0/agda/src/Interface/Choice.agda). A side selects one of two arguments.

```agda
pickSide : {B : Set} → Side → B → B → B
pickSide left  l r = l
pickSide right l r = r
```

Imagine we are given a selector `choose` with the result type still open. We want to know which side it represents. We could try numbers, strings and syntax trees. There is a better test.

```agda
side = choose left right
```

To see why it works, write down exactly what uniformity means. For every function $k : B → C$ require

$$
k(choose_B(l,r)) = choose_C(k(l),k(r)).
$$

This equation says that selecting and then changing the answer gives the same result as changing both answers and then selecting. It is called **naturality**. We require the equation explicitly. Inferring it solely from a polymorphic type would need a suitable parametricity theorem for the language.

Now take the original two arguments to be `left` and `right`, and use the function $k$ that sends them to any desired $l$ and $r$. The equation becomes

$$
choose_B(l,r) = k(choose_{Side}(left,right)) = pickSide(side,l,r).
$$

We have reconstructed a side and proved that it explains every answer. It is unique because applying any proposed selector to the two labels recovers its side. This is the covariant Yoneda lemma in a very small example. Giving two values of $B$ is the same as giving a function from the two sides to $B$.

A subtlety worth keeping in mind throughout the note is that **always picking the other side is also natural**. Naturality tells us there is a consistent choice. The branch law tells us whether it is the intended choice.

## 2. The general result, with the proof

Work first in an ordinary locally small category $C$. Its objects might be types and its arrows total functions. Write $C(X,A)$ for the set of arrows from $X$ to $A$.

Think of each $p : X → A$ as an $A$ varying in a context $X$. Given $u : Y → X$ we can change context by forming $p ∘ u$. This family of sets and changes of context is the representable presheaf $yA = C(-,A)$.

A presheaf $F$ supplies a set $F(X)$ in each context and a reindexing function $F(u) : F(X) → F(Y)$ for each such $u$. Reindexing respects identity and composition. A natural transformation from $yA$ to $F$ gives one function per context,

$$
α_X : C(X,A) → F(X),
$$

with the rule $α_Y(p ∘ u) = F(u)(α_X(p))$. The Yoneda lemma says

$$
\operatorname{Nat}(C(-,A),F) \cong F(A).
$$

**From left to right.** Give the transformation the identity on $A$. We get $a = α_A(\mathrm{id}_A)$.

**From right to left.** Given $a$ in $F(A)$, define $α_X(p) = F(p)(a)$. The composition law for $F$ is precisely the naturality rule we need.

**Why these are inverse.** Evaluating the constructed family at the identity returns $a$ by the identity law. In the other direction, substitute the map $p : X → A$ as the change of context in the naturality rule, starting with the identity on $A$.

$$
α_X(p) = α_X(\mathrm{id}_A ∘ p) = F(p)(α_A(\mathrm{id}_A)).
$$

That is the whole argument. The identity is a generic input because every input can be obtained from it by substitution. The dual argument reverses the arrows.

| View | Family | What must commute? | Recover the underlying map |
| --- | --- | --- | --- |
| Inputs in context | $C(X,A) → C(X,B)$ | Precomposition by any change of context | Apply at $X=A$ to the identity on $A$, obtaining $A → B$ |
| Observations with varying result | $C(A,X) → C(B,X)$ | Postcomposition by any change of result | Apply at $X=A$ to the identity on $A$, obtaining $B → A$ |

The reversal in the last row matters. A conversion $f : A → B$ lets anyone with a **B-observer** build an **A-observer** by composing with $f$. To recover $f$ itself, give this adapter the identity observer on $B$.

### What “determined by its relationships” means

Put $F = C(-,B)$. The lemma tells us that every natural adapter of inputs is composition with a unique map $A → B$. Distinct maps give distinct adapters. This is the meaning of the Yoneda embedding being **fully faithful**.

If the adapter has a natural inverse, the corresponding maps are inverse because their compositions act like identity adapters. Thus naturally isomorphic representables give isomorphic objects. A collection of unrelated bijections, one per context, omits the key hypothesis.

Uniqueness is relative to the adapter we supplied. Two different natural isomorphisms can encode two different automorphisms. Yoneda does not choose between identity and negation on Bool.

## 3. How universal properties give canonical conversions

A product specification asks for two components in each context. Put

$$
F(X) = C(X,A) \times C(X,B).
$$

A representation $P$ of the product supplies a natural bijection $φ_P : C(-,P) ≅ F$. In one direction it projects. In the other it pairs. Evaluating $φ_P$ at the identity gives the two projections. The representation includes these **named** observations.

Given a second representation $Q$, the composite $φ_Q^{-1} ∘ φ_P$ is a natural adapter. Yoneda recovers the actual conversion

$$
c_{PQ} = φ_{Q,P}^{-1}(p_1,p_2),
$$

where $φ_{Q,P}$ denotes the component of $φ_Q$ at context $P$. In programmer's terms, pair the two projections of $P$ using the constructor of $Q$.

For a third representation $R$, the middle adapter and its inverse cancel. Hence $c_{QR} ∘ c_{PQ} = c_{PR}$. This gives a useful test for a fast direct conversion. Prove that the two projections are right, and uniqueness proves agreement with the reference route. No further comparison of implementations is needed at this level.

The [companion note](NOTE-REPRESENTATION.md#canonical-maps-in-lean) works this out using ordinary functions and applies a related uniqueness argument to C6. Yoneda explains why the construction recurs whenever two implementations represent the same specification.

## 4. A concrete theorem to try in CLeaP

CA7 gives us two encodings, `Side` and `Code`, with independent eliminators. Its law `Keeps` requires, for every result type and arguments,

```text
pickCode (convert s) l r = pickSide s l r
```

There is a short proof that any such conversion agrees pointwise with `straightTo`.

1. Instantiate the result type with `Code` and the arguments with `c0` and `c1`.
2. Prove `pickCode c c0 c1 = c` by cases on `c`.
3. The law now gives `convert s = pickSide s c0 c1`. The right side equals `straightTo s` by cases on `s`.

Conversely that pointwise equality and `straight-keeps` give the general law by substitution. This particular family has a **complete test**. The generic observation determines the map, even without assuming it invertible. The existing `Keeps` takes a correspondence, so a useful strengthening would first state the law for a mere function.

This is proposed reasoning, not a claim that CA7 already contains this theorem. The proof works with ordinary equality in the compatible core. A different question is whether a dependent client can be transported conveniently along the resulting structured equivalence.

### Why naturality alone misses the swap

For a fixed side, both the straight and crossed implementations commute with mapping a function over the two possible results. Both have inverse maps. Both agree with transport along their own univalent paths. Only one respects the independently fixed interpretation of left and right. The generic test finds the error because it supplies distinguishable labels. Asking both branches to return zero would hide it.

## 5. What may a client actually observe?

There is a danger in passing too quickly from Yoneda to programming language semantics. A private store normally gives clients neither the identity observer on its raw representation nor arbitrary functions out of it. Such an observer could reveal every cache entry and allocation detail. The abstraction deliberately excludes it.

Fix a family of legal tests $t$ and equality of their results. Define $a ∼ b$ to mean that all legal tests give equal observations. For different implementations use paired tests from the **same abstract interface**, with an explicit comparison on results.

Three questions now replace the unrestricted appeal to Yoneda.

* **Separation.** If all tests agree, do the abstract states agree? For raw equality this asks whether the tests are jointly injective. For a quotient it asks whether they distinguish its classes.
* **Closure.** Does agreement survive each public operation, including its returned value and successor state? Otherwise another legal continuation may reveal a difference.
* **Realisation.** Does a coherent set of proposed answers come from any valid state? Uniqueness alone gives no construction of one.

If we restrict the input contexts $X$ to a subcategory of probes, the corresponding restricted Yoneda functor need not remain fully faithful. When it does, the probes are called **dense**. Separation of points alone is weaker. Arbitrary black-box tests may not even form such a functor. Start with the three concrete obligations above.

### A store with shadowed bindings

Suppose a store has finite keys and first-match lookup. The lists `[(x,1)]` and `[(x,1),(x,7)]` agree on every lookup. Sending a list to its table of optional values is canonical. Reconstructing the original list from that table is impossible in general.

For the interface of empty, lookup and update, prove that related inputs give related outputs. A client built from those operations then sees the same answers, by induction on its operations. Add an operation that pops the first binding and the second list can expose 7. The previous relation is no longer closed. We must strengthen the abstract state or decline the new operation.

For a finite key enumeration we can implement a canonical list from a table. The round trip on arbitrary lists gives lookup agreement. A raw inverse theorem requires restricting the representation or passing to a suitable quotient. No choice of univalence principle restores discarded information.

### A residual answer with the wrong correlation

The [architecture guide](ARCHITECTURE.md) uses a relation $x = y + 1$. Replacing $y$ on the right by a fresh independent variable can preserve the sets of possible values of $x$ and $y$ separately. The joint valuation $(1,7)$ distinguishes the relations. Two projections which separate ordinary pairs need not separate **sets of pairs** when each is observed only through its image.

A better probe asks whether a complete valuation satisfies the answer. Renaming or extending the visible context should commute with the corresponding change of valuation, with existential treatment of hidden variables. State the law before proving it. This is a candidate for a naturality argument. A representation theorem would additionally have to establish which families of model observations are expressible by the residual language.

### The same answers with different evidence

| Observation | Distinction it loses | Useful counterexample |
| --- | --- | --- |
| Inhabitation | Values and witnesses | One success returning 0 versus one returning 1 |
| Set of values | Multiplicity | One zero versus two zeros |
| Bag of values | Positions and choice labels | Swap the two occurrences in CA5 |
| Alternative list without sites | Origin of the events | C6's compensating collision and split |
| Complete successful derivations alone | Work and progress under a bound | CA5's failure-first and coin-first searches at zero fuel |

Choose the relevant result equality for each client. A proof about a bag cannot discharge a promise about scheduling, and an empty list cannot by itself discharge an absence claim.

### Why a bag has a different universal property from a list

Let an answer type $A$ be fixed. Imagine giving every answer a score in a monoid $M$ with unit and an associative operation. Extend the score to a list by folding in order. The unit fixes the score of an empty list. The singleton scores and preservation of concatenation determine the score of every list by induction. For example, adding one for each occurrence counts all successes. Concatenating singleton labels records their order.

This says that monoid homomorphisms from the list monoid on $A$ to $M$ correspond naturally to functions from $A$ to the underlying set of $M$. Postcomposing by a monoid homomorphism commutes with folding. The dual Yoneda argument now applies **in the category of monoids**. Two implementations with this universal property have a unique monoid isomorphism preserving the chosen singletons.

Require the target operation to commute and the fold can ignore order. The free commutative monoid gives finite bags. Require idempotence too and duplicates become invisible. The free commutative idempotent monoid gives finite subsets. Each change of permitted observers changes the specification. The canonical list-to-bag map preserves singletons and combination. There is no inverse that restores the original ordering.

This provides a practical review question for finite, completed search. Does the proposed optimisation preserve the client's fold? A scheduler may reorder answers and preserve every bag fold. The observer that concatenates labels can still detect it. With a cut, even the bag returned so far may change.

### Independent and shared choices

For independent fully demanded occurrences $A$ and $B$, a pair in context $X$ is a pair of maps $X → A$ and $X → B$. Suppose instead each occurrence reports a decision in a common set $D$, by maps $f$ and $g$. Require the two reports to agree. The specification in context $X$ is now pairs of maps $a,b$ satisfying $f ∘ a = g ∘ b$. Substitution preserves this equation. Its representing object is the pullback, often written $A ×_D B$.

For two coins with both reports the identity on the same two labels, only diagonal pairs remain. A heap implementation and a decision-table implementation would have a canonical comparison if each represented this same functor with these same projections. That is a proof obligation. A match on two closed examples is insufficient.

In actual CLeaP an undemanded choice may have no report. Two partial assignments can be compatible without being equal. Test whether compatible assignments have a unique least union and whether restricting a context preserves the required construction. Counting arbitrary total completions would introduce artificial multiplicity. If compatibility is stored as evidence, ensure it cannot create additional counted occurrences. This is a proposed model to test against [CA4B](reports/REPORT-CA4B.md).

## 6. Where to use the lemma, and where to stop

For the next representation change, write the following four lines in the design review.

1. **Inputs** — what varies, and which substitutions are legal?
2. **Observations** — what can a client ask, and which changes of result must commute?
3. **Reconstruction** — what generic input or complete family recovers the comparison map? What existence and uniqueness laws justify that claim?
4. **Counterexample** — which wrong but invertible map, hidden state or lost dependency would defeat a weaker test?

When two interfaces represent the same functor, derive the comparison and its composition law. When there is redundancy, prove a relation or work with a quotient. When information is intentionally lost, specify the one-way guarantee. A finite sampling of outputs is useful regression evidence in all three cases.

This note uses ordinary set-valued Yoneda. In a proof-relevant development we must decide what the elements of each set represent. A set may contain many distinct derivations of the same value. For genuinely higher mapping spaces the corresponding statement needs coherent higher structure. Ordinary pointwise equations do not supply that coherence automatically. The Structure Identity Principle can turn a suitable structured equivalence into a path once its hypotheses are established. Neither the uniqueness argument nor the executable comparison requires that extra step.

## Reading further

* Tom Leinster, [Basic Category Theory](https://arxiv.org/abs/1612.09375), chapter 4, especially Theorem 4.2.1 and the Yoneda embedding. Try both arrow directions with the identity as input.
* [Cubical.Categories.Yoneda](https://agda.github.io/cubical/Cubical.Categories.Yoneda.html) gives a formal account. Check the variance and universe levels before comparing its statements with the notation here.
* Angiuli, Cavallo, Mörtberg and Zeuner, [Internalizing Representation Independence with Univalence](https://arxiv.org/abs/2009.05547), for implementations with redundant representations.
* Within CLeaP see [CA5](reports/REPORT-CA5.md), [C6](reports/REPORT-C6.md) and [the architecture investigation](NOTE-REPRESENTATION.md#proposed-investigation).
