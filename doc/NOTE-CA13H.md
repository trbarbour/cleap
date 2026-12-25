# What does a constraint solver count?

## From Boolean unknowns to constraint logic programming in CLeaP

[CA13H report](reports/REPORT-CA13H.md) · [Architecture](ARCHITECTURE.md#solutions-witnesses-derivations-and-observations) · [Investigations](TASK-AGDA-CLP.md)

Imagine asking CLeaP for two Booleans that agree. A search can draw two bits, test equality, discard two of the four branches and return the other two. A constraint solver can give a very different kind of answer straight away.

> Return $(u,u)$, where $u$ is an open Boolean.

That is already a complete description of the answer. If the caller later requires the second bit to be true, the first follows immediately. If the caller wants a list, there are two pairs to print. Until then, the program can pass the relationship itself to its next computation.

This is the attraction of **constraint logic programming (CLP)**. A program can compute with a description of its solutions. Enumeration becomes a decision the client can sometimes postpone indefinitely.

There is a catch. Ask the solver how many answers there are and it needs to know what you mean by *answer*. A visible value, an assignment of all the unknowns and a successful execution can give three different counts. Understanding why is the key to using CA13H in CLeaP.

## 1. A small solver with a strong guarantee

A **valuation** assigns a concrete value to every unknown in a specified context. For $n$ Boolean unknowns, think of a row of $n$ bits. A valuation $\rho$ is a **model** of a constraint $C$ when it makes that constraint true, written $\rho\models C$.

CA13H supports finite conjunctions of bindings to constants, equalities and disequalities between Boolean unknowns. Its [language](../agda/clients/CA13H/Language.agda) defines satisfaction before choosing any representation for the solver.

Suppose we tell the solver that $x=y$, $y\ne z$ and $z=w$. One possible store is

| Unknown, oldest first | Definition |
| --- | --- |
| $x$ | Open |
| $y$ | $x$ |
| $z$ | Negation of $y$ |
| $w$ | $z$ |

We get exactly two rows, FFTT and TTFF. Adding $w=\mathrm{True}$ leaves FFTT. Adding $x=\mathrm{True}$ after that gives a contradiction. The solver need never construct the sixteen possible rows to do these updates.

### Why the representation matters

The essential lines of [Store.agda](../agda/clients/CA13H/Store.agda) are short.

```agda
Form : Nat → Set
Form n = Bool × Maybe (Var n)

Store : Nat → Set
Store zero    = ⊤
Store (suc n) = Store n × Maybe (Form n)
```

To add the next entry, start with a store for $n$ unknowns. Leave the entry open, or give it a form. A form denotes a constant bit or an older variable with an optional negation. Notice the **n** in `Form n`. The new variable cannot name itself or a future variable. Following a reference strictly decreases age, so a cycle cannot be written.

This also tells us how to construct a model. Walk forward from the oldest entry. Choose false for an open variable and evaluate each definition using the bits already available. The proof `model-in` shows the result satisfies the store. A contradictory update returns no store. Every store the type admits has a witness.

There is an architectural lesson here. We could instead store unrestricted references, run a cycle check and prove that every update preserves acyclicity. The age index removes that obligation from every client. We still have to prove that an update gets the equation right. A missed negation would be perfectly well typed.

### What the proofs say

Write $M(S)$ for the valuations admitted by a store, interpreting a failed update as the empty set. The central law is

$$
M(\operatorname{tell}(S,c))=\{\rho\in M(S)\mid\rho\models c\}.
$$

In Agda this is a constructive equivalence of membership conditions for each valuation. No equality of predicate functions is needed. At the level of models we can add constraints in either order, group them differently or repeat one. These freedoms follow from intersection. The actual store terms, work and intermediate states can differ.

| Question | Evidence in CA13H |
| --- | --- |
| Did we keep exactly the compatible assignments? | [Store](../agda/clients/CA13H/Store.agda) proves `tell-exact` and `solve-exact`. |
| Could failure have discarded a solution? | `contradiction` proves failure iff no satisfying valuation exists for the whole problem. |
| Can these variables jointly take these values? | [Query](../agda/clients/CA13H/Query.agda) proves `can-exact` and `projected`. |
| What remains after hiding the newest variables? | `hide-exact` gives both directions between membership and existence of an extension. |
| What if we demand the entire list? | [Enumerate](../agda/clients/CA13H/Enumerate.agda) proves `same-list` against [Brute](../agda/clients/CA13H/Brute.agda), including enumeration order. |
| How many models are there? | `listed-count` justifies doubling the count for each open entry and leaving it unchanged for each definition. |

With 100 Boolean variables tied together by equalities, there are $2^{100}$ candidate rows and two models. A chain of definitions represents both. This illustrates the opportunity for compact representation. The study made no speed claim. Even an exact counting recurrence needs its compiled cost checked before we assume efficient execution.

## 2. The information lives between the variables

Suppose a solver reports that $x$ can be either bit and $y$ can be either bit. Can they both be true?

| Constraint | Possible $x$ | Possible $y$ | Allowed pairs | Both true? |
| --- | --- | --- | --- | --- |
| $x=y$ | F, T | F, T | FF, TT | Yes |
| $x\ne y$ | F, T | F, T | FT, TF | No |

The individual answers are identical. The sets of pairs are disjoint. [Controls](../agda/clients/CA13H/Controls.agda) proves in `marginals-dont-decide` that no procedure given only the individual possibilities can always recover the joint answer.

This is also why sharing matters. In illustrative functional logic notation,

```haskell
let x = False ? True in (x,x)
```

can produce FF and TT. Two fresh choices in `(False ? True, False ? True)` can produce all four pairs. The joint observation distinguishes these programs. Either coordinate in isolation misses the difference.

Sharing a choice and enforcing equality between two draws can agree on final pairs. Their demand and fuel can differ. With one unit of choice fuel a second read of a decided key is free, while drawing a second fresh key can cut before the equality guard runs. This is a first warning against treating a solver as a drop-in search engine.

## 3. Count the rows, the answers or the ways?

A **derivation** records how the program reached a success. An **occurrence** is the corresponding success as distinguished by the search contract. Two branches returning the same Boolean can supply two occurrences. Replaying the same source derivation at higher fuel need not create another one.

Here are the small [checked trees](../agda/clients/CA13H/Occurrences.agda) in words. Assume enough fuel. A draw here actually performs the choice, even if the result is discarded. A lazy binding alone need not do that.

| Program | Total models in the indicated context | Ordered outputs | Distinct visible results |
| --- | ---: | --- | ---: |
| Draw $x,y$, keep equal pairs | 2 | FF, TT | 2 |
| Draw $x,y$, show $x$ | 4 | F, F, T, T | 2 |
| Declare $x,y$, draw only $x$ | 4 | F, T | 2 |
| Choose between two copies of a draw of $x$, with the branch label outside the model | 2 | F, T, F, T | 2 |

**Hiding.** In the second row, each visible answer has two witnesses for the hidden bit. Existential projection retains the fact that an extension exists. It forgets how many extensions there were.

**Demand.** In the third row there was never a decision about $y$. Enumerating all completions introduces occurrences which execution never produced. Declaring a variable and drawing it are different actions.

**Alternative proofs.** In the last row the branch itself contributes information. Repeating a conjunct has no effect on the models. Duplicating a successful alternative can double its occurrences. Logical idempotence alone cannot justify eliminating the branch.

**Order.** Exchange the arms of a single draw. The model set and the bag of results stay the same, but the first answer changes. CA13H's `same-list` compares two enumerators of valuations. A separate theorem is needed to compare either with a particular source program.

## 4. What the first correspondence theorem should say

Start with a fixed ordered prefix of distinct Boolean draws, followed by deterministic guards and a deterministic return expression. Every path draws every key, each exactly once. There are no independent sources of repetition. At sufficient fuel, read a successful path's decisions to obtain a satisfying valuation. Conversely, use that valuation to follow the draws. Satisfaction lets the path pass the guards. Prove that these two maps undo one another.

For a program $P$, constraint problem $C_P$ and return function $f$, the desired statement at each result $v$ is

$$
\operatorname{Derivations}(P,v)\simeq
\sum_{\rho:\operatorname{Models}(C_P)} (f(\rho)=v).
$$

The right side is a dependent sum. Its elements identify the satisfying row and give evidence that it returns $v$. If two hidden rows both return $v$, both are present. The equality here is on finite data. We count the rows once each. We have no reason to count different proofs of a guard as different program branches.

Even this bijection permits a permutation. For a first-answer client we also need an order argument. At insufficient fuel we need a separate account of cuts. [CA14C](TASK-AGDA-AFTER-528.md#ca14c) investigates this restricted case independently of CA13H. Connecting the two is a further obligation.

## 5. A lazy computation partitions the rows differently

Consider `if x then y else False`. Both unknowns are Boolean. Demand the result and draw each bit only on first use.

| Decisions made | Total rows represented, in $xy$ order | Result |
| --- | --- | --- |
| $x=F$ | FF, FT | F |
| $x=T$, $y=F$ | TF | F |
| $x=T$, $y=T$ | TT | T |

The first path leaves $y$ open. Search yields F, F, T. Enumerating total models yields F, F, F, T. Reporting distinct possible outputs yields F, T.

The distinction is easiest to see by adding a later constraint. Ask for $y=T$. The first path is still possible because FT extends it. The second disappears. The third survives. If we had prematurely filled every unread bit with false to obtain one representative per path, we would now incorrectly reject the first path. **A witness of possibility is not an adequate residual answer.**

For this deterministic branching example the three paths partition the four valuations. A partial map with $u$ unconstrained unread bits represents $2^u$ completions. With residual constraints we must count the compatible completions. With independent branch labels, even two identical regions can occur twice. In the general case do not assume disjointness or divide by a uniform factor.

A useful object to investigate is a labelled successful derivation carrying its demanded decisions, remaining constraints and returned expression. A client can then ask for the existence of an extension, enumerate extensions or preserve one occurrence of the derivation. The theorem must say which. This is a proposal for symbolic execution. CA13H proves the store laws and the small examples, with no general translation from trees or narrowing yet.

## 6. Computing with answers

Suppose an arithmetic solver returns all nonnegative integer solutions to $x+y=10$ as

$$
0\le x\le 10,\qquad y=10-x.
$$

A caller requiring $x>7$ can refine the lower bound to 8 before listing anything. Over unrestricted integers we could drop the bounds and represent infinitely many pairs with one expression. These are illustrations of a future interface. CA13H handles Booleans only.

A residual answer needs a precise rule for instantiation. One valuation must extend the visible assignment, satisfy the whole store and yield the claimed returned value. Fresh private variables in independently produced answers need distinct names. Intentional sharing must survive composition. A confirmed answer needs a witness of consistency. If the solver cannot yet supply one, retain a candidate and its obligations.

Consider three questions about that answer.

1. **Can the client refine it?** Retain the original relation on every variable available for further constraints. Hiding a variable is appropriate only when it has left that interface.
2. **Can the client count witnesses?** A projected set can lose multiplicity. Keep the extensions or a certified count if promised.
3. **Can the client resume a computation?** A continuation may demand a previously unread choice. Keep the decision identity and evidence required to resume consistently.

## 7. What may a solver change?

| Client observation | What a replacement must establish |
| --- | --- |
| Is any solution possible? | Equivalent satisfiability |
| Is this tuple possible? | Agreement on joint membership for each visible tuple |
| How many assignments work? | Count in the same context with the same visibility convention |
| How often is each answer derived? | Multiplicity per result, with a correspondence of labelled occurrences when exposed |
| Which answer comes first? | The required order or prefix, including behaviour before the first yield |
| What can I see at this budget? | Bounded answers and the promised status under the stated fuel accounting |
| What happens after more constraints or a continuation? | Preservation under those extensions, including sharing and scope |

A solver may know more than the bounded search. Consider a fresh bit followed by a guard requiring it to differ from itself. At zero choice fuel the reference can return an empty list and a cut. The solver can already prove the guard impossible. Pruning preserves the set of possible successes. Replacing the run by immediate failure changes its status to exhausted.

Keep separate the claims that a particular answer is impossible, that no further success is possible and that the reference exhausted its frontier. A proof of the second can coexist with a cut. In the other direction, two constraint problems stopped after the same prefix can have identical intermediate stores and opposite eventual verdicts. Retain the constraints still owed. CA13H's constraint budget counts processed atoms. Search fuel counts choices. Neither is a proxy for the other.

## 8. A universal property for hiding

Think of a predicate $C$ on $X\times Y$ as the relation between visible assignments $x$ and private witnesses $y$. Projection $\pi$ forgets $y$. Substitution pulls a predicate $D$ on $X$ back to pairs by ignoring the second coordinate. Write this as $\pi^*D$.

The projected constraint holds at $x$ exactly when some $y$ makes $C(x,y)$ true. For every visible predicate $D$,

$$
\exists_\pi C\subseteq D
\quad\Longleftrightarrow\quad
C\subseteq\pi^*D.
$$

To go from left to right, a pair satisfying $C$ supplies the required witness. To go the other way, take the witness supplied by the existential and apply the implication on pairs. Both directions are constructive. In categorical language existential quantification is left adjoint to substitution here.

This characterises the projection as the **strongest visible consequence**. It follows from the original constraint and entails every visible fact that follows from it. Two implementations satisfying this property agree up to mutual entailment. Their representations can look quite different. To characterise the entire relation, quantify over all predicates or justify that the available tests distinguish it. A restricted solver language may lack a formula for the exact projection.

CA13H's `hide-exact` supplies the concrete extension law for dropping a suffix of newest entries. Older definitions cannot depend on those entries. Every old model extends by evaluating them in order. Arbitrary forgetting may require a new representation. For example, hiding the shared $x$ in $y=x$ and $z=x$ must retain $y=z$.

## 9. What type theory adds

For a fixed $x$, compare the witness type and its propositional truncation in HoTT.

$$
\sum_{y:Y} C(x,y)
\qquad\text{and}\qquad
\left\|\sum_{y:Y} C(x,y)\right\|.
$$

The first can retain the choice of $y$. The second expresses mere existence. When $C$ is a proposition, different witnesses can still give different elements of the sum. Truncation deliberately removes that distinction. An existence proof alone does not provide a general operation that selects a witness for computation.

The fibre of the return function over a visible answer collects the models returning it. Equivalence of fibres can establish witness preservation. Identifying those fibres with successful derivations requires the additional maps of section 4 or a more general account of demand. Structured equivalence would also need to respect such operations as extension, projection and observation. Univalence cannot choose which observations matter or prove the correspondence for us.

These ideas help specify executable programs without adding a truncation axiom or a full Cubical dependency to the verified core. See [Where type theory meets category theory](NOTE-CATEGORY-THEORY.md) and [Yoneda and observable behaviour](NOTE-YONEDA.md).

## 10. How far does the solver generalise?

Every successful CA13H store has $2^k$ models for some number $k$ of independent open entries. The formula $x\lor y$ has three models. The checked `no-store-for-or` rules out a single such store for that relation. A split into $x=T$ and $x=F,y=T$ works for membership and is disjoint. Splitting into $x=T$ and $y=T$ covers the same relation but counts TT twice if we simply add the two counts. Whether overlapping branches denote two derivations depends on the source.

Over a three-element domain, $x\ne y$ no longer determines $x$ given $y$. The representation argument for Booleans no longer applies. Disjunction, arithmetic, term unification and finite-domain propagation each deserve their own representation and evidence. Even a solver that only sometimes detects inconsistency can be useful if each rejection is justified and all unresolved obligations survive.

The [next investigations](TASK-AGDA-CLP.md) ask how to connect the fixed-draw proof to the solver, account for partial demand, specify interchangeable domains, return refinable answers and use the solver to prune. The common design rule is simple. **Decide what the client may observe before choosing which information to discard.**
