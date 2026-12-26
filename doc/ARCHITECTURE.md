# CLeaP architecture principles

15 December 2026 · Updated 26 December 2026 for Curie’s Principle · Supplement to [DESIGN.md](DESIGN.md) · [Adoption plan and acceptance tests](ADOPTION.md)

**A CLeaP program describes a relation. A run spends a finite budget finding evidence about that relation.** A successful run may represent infinitely many solutions. An unsuccessful run can establish impossibility only if it carries an adequate completeness argument.

Consider a query with fresh Peano numbers `x` and `y`, the constraint `x =:= succ y` and result `(x, y)`. One residual answer should describe every pair `(n+1, n)`. Replacing the second result component with a fresh `z` preserves both coordinate projections but admits `(1, 7)`. That single test distinguishes a system that preserves dependencies from one that merely computes plausible values for each variable. It motivates the semantics, representation and verification strategy below.

## How to use this guide

Keep [L1–L12](DESIGN.md#requirements). The following obligations are summarised here for review. See [DESIGN](DESIGN.md#requirements) for the requirements and [TRACE](TRACE.md) for evidence. They do not describe the present level of verification. The [Step 3i report](reports/REPORT-3i.md) records the implementation baseline.

| ID | Requirement | Review question |
| --- | --- | --- |
| L13 | Constructive core and explicit computational witnesses | What executable object supplies the witness, decision or bound? |
| L14 | Preservation of scope, types and state validity | Which theorem prevents two incompatible demands on the same hole? |
| L15 | Independent source semantics | Could the specification catch the same mistake in two backends? |
| L16 | Compositional semantics and proofs | What facts about a component suffice to reason about its use? |
| L17 | Preservation of solution spaces | Are all correlations preserved, including those involving hidden variables? |
| L18 | Explicit observations and equivalence | Can any permitted context distinguish the proposed rewrite? |
| L19 | Effective convergence of bounded search | Which resources grow and which work is eventually scheduled? |
| L20 | Auditable assumptions | What must a user trust to accept this particular result? |
| L21 | Representation independence | Which laws let us replace a data structure or algorithm? |
| L22 | Explicit proof obligations | Can another prover or a human supply the same evidence? |
| L23 | [Architectural integrity](#9-architectural-integrity) | What would we choose today if we were starting from scratch, and why? |
| L24 | [Weakest sufficient assumptions](#10-weakest-sufficient-assumptions) | Which guarantee would fail if we dropped this assumption? |
| L25 | [Information hiding](#11-information-hiding) | What can this client observe if the implementation changes? |
| L26 | [Stable dependencies](#12-stable-dependencies) | Which clients must rerun, and which should be unaffected? |

## 1. Give the source a meaning before choosing an algorithm

### Constructive logic programming

KiCS2 supplies techniques for implementing sharing, narrowing and search. Using these techniques commits CLeaP to no particular classical axiom. Even ordinary definite Horn clauses have a constructive reading. To establish a goal, select a clause, supply witnesses for its local variables and establish its premises. A successful derivation contains evidence. Failure to find a derivation within a bound establishes far less.

There is no single type-theoretic successor to logic programming. Three complementary ideas are useful here.

* **Relations as types or propositions.** Define `Solves Γ e ρ v` as a judgement about an expression, an environment and an observable result. Inductive rules can describe finite successful derivations. Put data needed at run time in `Type`.
* **Proof search as execution.** Clause selection, unification and the order in which subgoals are explored can be studied independently of what makes a derivation valid. Uniform proofs and logical frameworks such as LF illustrate this approach. Any proposed completeness claim still needs hypotheses about the fragment and scheduling.
* **Relational execution.** A single relation may support many directions of use. An executable search can return a substitution with residual constraints long before it has a ground witness for every variable. Preserve this capability when adding dependent types or proof arguments.

For example, the relation `Add a b c` can have rules `Add zero b b` and `Add a b c → Add (succ a) b (succ c)`. A derivation can check a triple. An evaluator might compute `c` given `a,b`, while a solver finds decompositions of `c`. Proving the rules correct alone supplies neither an enumeration strategy nor a termination bound for every mode. Keep KiCS2 as a candidate implementation and require it to implement the agreed source observations.

In particular, do not derive negation from unsuccessful bounded search. If negation is introduced, give it explicit logical rules and state when a negative result is justified. A verified decision procedure for a closed constraint is a good first case.

### Three separate responsibilities

| Layer | Defines | Independence test |
| --- | --- | --- |
| Source theory | Well-formed expressions, binding, partial information, demand, derivability, observations | Can state and prove a sharing example without importing the lifter, lifted constructors or search |
| Translation and execution | Generated Lean, identifiers, narrowing, unification, constraint stores, scheduling | Can replace a representation while retaining the source theorem |
| Verification | Correspondence between source and target, state preservation, search soundness and coverage | A mutant that duplicates a shared choice fails a specified check even if Lean accepts its types |

[Reference.lean](../KicsLean/Reference.lean) concerns a reference unifier. [Correspondence.lean](../Cleap/Tests/Correspondence.lean) validates particular generated definitions. Both are valuable. Q12 additionally needs a small language with its own binding and evaluation rules. Its very first example should distinguish **two uses of one binding** from **two evaluations of one expression**. The [first source milestone](ADOPTION.md#s1-independent-source-rules) defines the scope.

## 2. Preserve demand, sharing and effects

For a coin yielding 0 or 1, `let x := coin; (x,x)` gives the diagonal. `(coin,coin)` gives all four pairs. A semantics that independently substitutes the set `{0,1}` at each variable occurrence loses this distinction. Pass an environment that relates occurrences to bindings, or use a let-based calculus with explicit sharing. A definition of `let` that eagerly requires a total successful value also gets `let x := failed; zero` wrong.

At every binding boundary specify what is shared, what is fresh and what is demanded. Captured choices persist across uses of a closure. Choices allocated in its body are fresh per invocation. A partially applied function keeps the arguments already supplied. These are semantic obligations of D27. The numeric supply paths are one implementation.

Track possible effects internally even if they never appear in user syntax. Include branching, fresh allocation, failure, constraint introduction, demand for ground data and observation of search. An ordinary deterministic callee can still force a failing argument or trigger enumeration. Distinguish this from a function that can safely be evaluated eagerly. Infer effects conservatively and use proved sufficient conditions to justify inlining, beta and eta rewrites, common subexpression elimination, memoisation, specialisation or a deterministic fast path.

Keep L11. Types, indices and proofs in the host remain deterministic. A term that stands for a computation during elaboration can have ordinary Lean equalities that are invalid as rewrites of the source program. In particular, reflexivity of a skeleton does not justify identifying two evaluations of `coin`. Validate all uses of host equations across the translation boundary. Avoid a general axiom manufacturing proofs for unresolved preconditions.

## 3. Decide what equality a client can observe

| Relation | Permitted use |
| --- | --- |
| Lean definitional equality | Kernel conversion and elaboration |
| Propositional equality `a = b` | Rewriting with a proof in the appropriate theory |
| `BEq.beq` | Execute the resolved user operation, which may implement a different comparison |
| `Decidable (a = b)` | Supply evidence for one side of equality when an executable decision is required |
| `a =:= b` | Constrain a space of valuations according to the specified demand and unification rules |
| Logical equivalence of constraints | Preserve the same models after accounting for private variables |
| Observational equivalence of programs | Permit replacement in the stated class of contexts |

Require evidence such as the appropriate `LawfulBEq` laws before using Boolean comparison as mathematical equality. Even that does not prove that replacing a comparison with unification preserves the behaviour on **unknown** inputs. Likewise, preserve the resolved `OfNat` instance and implicit arguments. A Peano-shaped type may interpret a numeral in a surprising but legal way.

### Solutions, witnesses, derivations and observations

**Preserve the distinction between a solution, a witness, a derivation and an observation. Permit changes of representation and computational strategy whenever they are proved to preserve the information required by the client.** Apply this principle within the existing effect, constructivity and trust requirements.

A solution states what holds for visible variables and a result. A witness supplies a particular extension satisfying all constraints. A derivation records how the source establishes a success. An observation specifies what a client may learn, including through subsequent refinements or continuations. State the context, which private variables may be hidden, what identifies a repeated occurrence and which order or budget is observable. Give each replacement the corresponding preservation theorem.

For example, drawing two bits and returning only the first gives four derivations and two visible values. Leaving the second bit undemanded gives two derivations in the same four-row valuation space. Projection alone cannot justify a change to an occurrence-sensitive collector. See [the worked examples](NOTE-CA13H.md).

### Sets, bags and order

`zero` and `zero <|> zero` have the same set of ground answers. An exhaustive bag collector can count one success in the first case and two in the second. A tree-order collector can distinguish `a <|> b` from `b <|> a`. Thus L4's set interpretation is useful for ordinary solution queries but insufficient for all D24 contexts.

Use a relation for ordinary solution membership. Before exposing encapsulated search, specify which successful derivations count, how outer choices are factored out, what reordering is permitted and whether duplicates from repeated fuel rounds count. Replaying a path at higher fuel should not invent a new source derivation. D23's suppression of repeated paths and elimination of equal **values** are different operations.

If D24 retains ordered bags, define a canonical source order independent of worker arrival order. Require a stronger preservation theorem inside capsules or restrict optimisations there. A partial bag cannot support a sound negative `isEmpty` test. A first-answer API that exposes timing belongs behind its own explicit interface. Keep budgets and diagnostic counters outside ordinary value equivalence unless the API makes them observable.

### Curie's Principle

**Preserve the symmetries of the problem in its observable answers.** State which transformations preserve the sorts, constraints and observations. For a reversible change of coordinates `g`, require `Answers(g q) = g (Answers(q))` at the declared equality. In particular, a symmetry that fixes the query preserves its whole answer relation. It may exchange individual solutions.

For example, swapping the two distinct bits in a pair exchanges `(0, 1)` and `(1, 0)`. Neither answer is fixed. A search may visit one first. If the interface promises a distinguished answer or an order, identify the extra input or convention that breaks the tie. Test the transformation on both the query and the answers, including any observable multiplicities.

**Integer bounds.** Negating an inequality reverses its direction. For integer `x` and rational `b`, the exact upper bound is `x ≤ ⌊b⌋` and the exact lower bound is `x ≥ ⌈b⌉`. They agree under sign reversal because `⌈−b⌉ = −⌊b⌋`. Check both signs and both directions. Truncation towards zero is symmetric as a map on values, yet replacing both endpoints of `½ ≤ x ≤ ½` by zero admits a spurious solution. Symmetry and preservation of models (§5) are separate obligations.

### What univalence changes

Lean identifies proofs of the same proposition by definitional proof irrelevance. Since equality lives in `Prop`, uniqueness of identity proofs follows for Lean equality. Proof erasure also affects execution. These are distinct design questions. In homotopy type theory, univalence relates identity of types in a universe to equivalence of those types. It neither equates all equivalent programs by reduction nor selects the right observations for a language. Even within HoTT, sets have unique identity proofs.

The useful architectural lesson is to say **which structure an equivalence preserves**. A bijection between carriers can exchange the meanings of two constructors. A correct connection must preserve constructor tags, field positions, demand, narrowing and the relevant observations. Record these laws in Lean structures with explicit maps or relations. Neither a new foundational axiom nor a change of proof assistant is needed for that work.

### Changing a representation

For review, start with a client that can tell a good conversion from a bad one. Name its observations and the operations that must preserve them. Check the following principles in the [structured univalence and representation independence investigation](NOTE-REPRESENTATION.md) before proposing any new common interface.

* **Specify the relationship at the level the client sees.** Give inverse maps for a reversible conversion, a relation and preservation laws for redundant representations, or a directed guarantee for information loss. State which inputs satisfy the invariant.
* **Make the choice of map accountable.** Name the structure and the law that excludes an unintended permutation. If several conversions qualify, make the choice explicit or show that the permitted routes agree for this client. Check identity and composition.
* **Verify the code that runs.** Connect the actual executable operation to the specification on arbitrary valid inputs. Budget, demand and cost need their own evidence. A path between representations alone supplies none of those guarantees.

These are review questions under §3. The investigation leaves the public contract, foundational requirements and choice of host unchanged.

### When may a conversion be called canonical?

A conversion is canonical **for a stated interface** when it satisfies the required laws and those laws determine it uniquely at the stated equality. Name the valid inputs, observations and permitted maps before drawing that conclusion. If two implementations give the same observations, claim agreement for those clients. To infer equality of the outputs themselves, show that the observations separate valid outputs. A branch label can separate two occurrences of the same value where a count cannot.

One way to obtain uniqueness is a universal property. For example, a product accepts exactly one map from each pair of observations with a common domain. Given two such products of the same factors, use one's projections to construct a map into the other. Both round trips preserve both projections, so uniqueness makes them identities. The same argument makes a direct conversion agree with a route through a third product. Existence alone would give none of these equations. See [the derivation and its limits](NOTE-REPRESENTATION.md#canonical-maps-in-lean).

For a Lean review, write down the equations a proposed executable map must satisfy. Prove existence by giving the map and uniqueness by comparing any two candidates pointwise. Check that a composite is admissible before invoking uniqueness. Keep the chosen map explicit when a symmetry survives. A first successful instance search cannot decide which symmetry the user intended. For dependent data, include the change of index and check that conversion commutes with substitution on valid environments.

### What Lean took from the Cubical pilot

The following is the Lean disposition of [CA6 §5](reports/REPORT-CA6.md) and the [independent review](REVIEW-CA5-CA6.md). It distinguishes reusable principles from the scope of the implementations that support them. [D24 and Q22](DESIGN.md) govern the public count.

| Pilot lesson | Lean decision and evidence | Limit or remaining test |
| --- | --- | --- |
| CA4B compared values under fixed decisions. | Use that argument for values. [`trace_iff_derives`](../Cleap/Bridge/TraceValues.lean) equates existence of a valid trace with the source judgement for the embedded term. | Assignments can differ on an unused field. Counting all assignments would overcount. |
| CA2 required an inverse correspondence for multiplicity. | [C5](reports/REPORT-C5.md) counts target derivations. [C6](../Cleap/Bridge/TraceCount.lean) gives inverse maps per value and proves `events_places` for ordered demands. | The finite translation has this theorem. Agreement with generated programs is checked on examples. |
| CA4A/B separated regions of identities. | [`eval_sim`](../Cleap/Bridge/TraceSim.lean) relates the heap and a partial decision map. A first demand extends the record, a shared read reuses it and a fresh execution can revisit the same source place. | Keep the untouched-region invariant when extending the language. A value equation cannot detect accidental sharing. |
| CA5 separated absence from an empty bounded result. | [C6 T8](../Cleap/Tests/TraceCount.lean) checks failure first and choice first. Both return no answers at fuel zero. Only the first exhausts. Both exhaust at one. | Rerun this pair on a scheduling change. Even a derivation bijection does not preserve the budget at which absence is certified. |
| CA4A injected a fault that replay could reproduce. | [C6 T10](../Cleap/Tests/TraceCount.lean) exchanges two choice numbers. Replay agrees on values, while `t10_refused` detects the wrong source place. [V27](reports/REPORT-V27.md) and [V28](reports/REPORT-V28.md) separately check emitted arms and matcher alternatives for the supported class. | T10 mutates the model translation. Repeat the fault at the generator boundary. V27 records calls, C6 records demanded decisions. Neither event determines the other in general. |
| CA1 refused unmarked repeated calls after the host lost a binding. | Decline a blanket refusal in Lean. [Q16](../Cleap/Tests/Q16.lean) distinguishes `viaRedex`, `viaLet` and intentional `twoCalls` from the written program. | Keep the three-way regression when changing elaboration or lifting. Revisit the decision if the written binding stops being available. |

**Next evidence for a generated query.** For the C6 fragment, retain the independently read source term and its places. Compare the emitted program with the translation used by the theorem at the levels claimed, including its correspondence of identities to places. Where expressions differ, require a proved relation strong enough to transport the ordered decisions. A check at one level warrants a claim at that level only. Replay with the same writer, equal answer bags and even identical alternative lists can all miss a change of place. Keep the compensating eight-result mutant and require the first wrong place to be reported. If evidence is missing, withhold the source correspondence claim. Existing target results and the counting gate retain their scope.

## 4. Design representations around the hard operations

### Types first, subtypes when justified

Russell's hierarchy of types addresses unrestricted self-application and paradox. Order-sorted algebra organises domain sorts by a subsort relation. Lean universe levels address a different question again. A CLeaP variable of a given type needs a consistent meaning even when the domain has **no** subtype ordering. (In many-sorted logic a *logical sort* is the type of a logical variable; this guide says *type*, *type code* for its representation, and *universe* for Lean’s `Sort u`. See [TYPE-TERMINOLOGY.md](TYPE-TERMINOLOGY.md).)

Start with many-sorted terms. Give each constructor a result type code and an ordered list of argument type codes. Track each live data root's type code and distinguish constructor decisions from ordinary branch selections. Derive child type codes from the signature. Require all aliases to respect the context and all state transitions to preserve it, including guard insertion, alias merging and model construction.

A useful counterexample is a lifted `N × (N × N)` with distinct holes `i` and `j` in its two fields. A structurally well-scoped map can alias `i` to `j`. The canonical undecided hole would have to decode as both a number and a pair. In the structural encoding these require incompatible arities. Per-type inhabitants cannot repair that map. The local instance theorem must quantify over type-compatible maps or reachable states carrying that invariant. See [the design review](https://github.com/trbarbour/cleap/pull/37).

Only add a subtype order for a demonstrated need. For instance, `Positive ≤ Nat` would require a specified inclusion, coherent compositions along different paths, a rule for narrowing under both restrictions and a completeness argument when several common subtypes are possible. Mapping `Nat` into `Int` does not by itself let an integer variable range over negative values after aliasing with a natural. Keep distinct roots and an explicit embedding constraint until those laws exist.

### Make invariants hold by construction where practical

**Choose representations whose construction rules enforce important invariants.** Identify the invalid states that cannot be built, the operations that rely on their exclusion and the semantic obligations that remain. Apply the same test to existing representations when revisiting them.

In [CA13H](../agda/clients/CA13H/Store.agda) a new entry can refer only to older unknowns. Every reference chain terminates. Evaluating entries in age order constructs a model of every store. Contradiction is a separate update outcome. A well-typed implementation could still reverse a negation, so require the independent theorem that an update retains exactly the compatible valuations.

Prefer a local index, restricted constructor or validated abstract type when it prevents a recurring error at reasonable cost. Where a raw representation better supports sharing, performance or interoperability, protect its boundary, check incoming data and prove preservation by every permitted operation. Compare the cost of using the invariant as well as constructing it. Keep representation details private so that clients depend on the resulting laws.

### Choose between indexed data and predicates deliberately

Use indices when they prevent commonplace mistakes locally, for example a typed source variable in a context. A compact raw map with a proof of `Valid Γ D` may suit a heterogeneous runtime better. For either representation, prove validity initially, preservation by each transition and existence of a joint model for every successful answer. Context growth must preserve old meanings. Derive one completion per canonical undecided class, shared by every occurrence.

[Transport.lean](../KicsLean/Transport.lean) uses two-sided inverses. A constructor-preserving Peano codec cannot round-trip an arbitrary raw product node. For a generic syntax, compare a reference indexed by type code with a raw reference restricted to its well-formed image. The latter needs proofs of closure and successful decoding. Keep ground valuation trees distinct from executable terms containing choices, guards, holes, failure and cut.

For each proposed representation, write down a competing design and compare the costs of constructing, sharing, matching, merging, projecting, decoding and proving preservation. Measure repeated fields, very deep aliases and contradictory constraints. A compact graph may expand exponentially when converted to a tree. Preserve the sharing already used by the [witness recipes](../Cleap/Meta/Admissible.lean).

Specify a map by lookup, a constraint by its models and an answer by its instances. Prove invariance under consistent fresh renaming, irrelevance of disjoint decisions and equivalence of alternative representations. Use executable data with extensional specifications. Introduce quotient types where they simplify the client laws and retain useful computation. Avoid making every runtime operation transport dependent data across propositional equalities.

## 5. Specify answers and constraint transformations by their models

Let `Sol(q,ρ,v)` mean that the source query has result `v` at the visible assignment `ρ`. Let `Inst(a,ρ,v)` mean that **one** coherent, well-typed valuation extends `ρ`, satisfies the entire answer store and yields `v`. Quantify existentially over private IDs. Two independent existential witnesses for the two coordinates of a pair would lose their correlation.

For a reported family `R` require the following separate properties.

1. **Soundness.** Every instance of every member of `R` satisfies `Sol`.
2. **Non-vacuity.** Every confirmed member of `R` has an instance. Keep an unresolved candidate separately labelled.
3. **Coverage.** Under the stated exhaustiveness assumptions, every solution is an instance of some member of `R`.
4. **Progress.** Under a specified fair schedule, each finitely derivable solution in the supported fragment is eventually covered. This may hold even when exhaustive termination is impossible.

A successful equality constraint on known, defined operands must preserve exactly the compatible prior solutions. If the operation branches, take the union of successor relations after hiding any new private variables. A binding of two fresh variables to zero would preserve a genuine instance while losing almost all solutions of `x =:= y`. For partial operands state separately what must be demanded, when mismatching constructors suffice, and how failure or a cut is propagated. Preserve the counterexample [`selfUnify_illTyped`](../KicsLean/Equality.lean) until the new hypotheses explain precisely why it is excluded.

A residual answer must support the refinements its interface promises. Keep unresolved constraints with the candidate. An open variable may have several genuine witnesses. A stopped solver may still owe a contradictory test. State which operations are exact, which return sufficient certificates and which may decline to decide. A proof that no success remains does not establish that a reference run exhausted its frontier. See [the CLP investigations](TASK-AGDA-CLP.md).

Use these laws to review CLP extensions.

* A derived constraint must follow from the current store. A split must cover the original models. A closed branch requires an inconsistency certificate. A purported model must satisfy the full store.
* Projection onto visible variables is existential quantification. Dropping `y` from `x = succ y` over naturals leaves `x > 0`. Dropping the atom entirely admits zero. Retain the residual store if exact elimination cannot be certified.
* Answer subsumption is inclusion of instance relations. Dropping a subsumed answer may preserve membership while changing a bag or derivation count. Recheck the observation contract.
* Treat a solver timeout or an unsupported theory as incomplete knowledge. No such outcome justifies closing a branch. Retain D13–D14's checked steps and checked models.

## 6. Keep the core constructive and the trust boundary visible

Adopt a project policy, with migration tracked in [A1](ADOPTION.md#a1-audit-and-constructivity).

| Scope | Target |
| --- | --- |
| Generated computation and designated core definitions | Retain existing axiom-free and structural checks. Identify any external call boundary explicitly. |
| CLeaP correctness proofs, generated evidence and verified examples | Permit at most `propext` and `Quot.sound` transitively. Exclude `Classical.choice`. Keep a stricter empty list wherever practical. |
| External Lean dependencies | Report the complete assumption set. Distinguish classical dependencies, other assumptions and executable availability. Assess each proof graph separately against its budget. |

**L13 distinguishes the result from its provenance.** A stock proof whose dependencies include Choice retains that label. A separately checked constructive proof can establish the same result. For the specific Lean 4.37.1 recursion interface, [I17B](TASK-I17B.md) requires a constructive realisation of its laws, a substitution argument and kernel replay for each affected client. State explicitly when the conclusion itself requires interpretation. Equality of two operators and identical compiled behaviour alone cannot certify that clients respect an interface. Keep the complete stock audit and the stricter rules for computation. No production exception is granted here.

Ban opening `Classical`, the `classical` tactic and direct classical principles in the verified core as a development rule. Check resolved dependencies as the authority. A tactic may import choice without spelling it. Conversely, a constructive proof by contradiction of a negation, or a case split using a concrete decision procedure, is legitimate. Isolate negative audit fixtures. A classical correctness proof can accompany an executable algorithm. That fact cannot certify constructive provenance or executable witness extraction.

Lean erases proofs in `Prop`. If clients must consume a witness, supply data in `Type`, for example a subtype with a checked property. A decision of `∃ x, P x` supplies a positive proof or a refutation. The positive proof alone provides no general executable projection to `x`. Use a witness-producing solver when the caller needs `x`. Keep executable availability, kernel reduction and logical assumptions as separate checks. Extensional axioms can obstruct reduction through casts.

For tier 2 preconditions, provide an explicit request to check an obligation on each demanded ground alternative. Require an executable decider, construct the local proof in the positive branch, fail only that alternative on a negative decision, and preserve a cut if grounding ran out of fuel. Begin with nondependent result types. [The existing combinators](../KicsLean/Rigid.lean) give the intended execution rule. A later symbolic implementation may propagate constraints earlier if it proves the appropriate preservation and progress laws.

Keep the trusted part small. A complex lifter, tactic or solver may propose an implementation, proof or certificate. Validate the result against a statement fixed independently from the proposed output. Record the source identity, resolved arguments, tier, observation and hypotheses in that statement. A kernel-checked theorem about a weaker proposition can be perfectly valid and useless. Require an explicit bridge from the user's declaration to the source syntax being certified.

A verified Lean definition also makes no promise about allocation, stack depth, compiler correctness, native dependencies or availability in a freestanding environment. Treat a Linux-kernel target as a separate feasibility project. Isolate a small first-order subset and specify memory, stack, ABI, failure handling and runtime services before considering deployment. Proof erasure alone cannot establish those properties.

### Agda audit classes and strictness

For the Agda study, classify each audited project module by its role. The verified core includes executable definitions whose behaviour the proofs establish. A module's ability to compile, its directory and its `--safe` header do not decide its role.

| Class | Permitted project imports | Builtin policy |
| --- | --- | --- |
| **Verified core** | Verified core only | Retain [CAF2's allowlist](../agda/caf2/src/Roots.hs) unchanged. Exclude `Agda.Builtin.Strict` from the entire dependency closure. |
| **Executable support** | Verified core and executable support | Same list plus `Agda.Builtin.Strict` for deliberate control of evaluation in clients, formatting and measurement. |

Apply the policy at each importing module, even when auditing an executable root. No core definition, source semantics, search theorem or certificate may depend directly or indirectly on support. Keep proofs of core behaviour in the core. A support program calling that function has its own obligations for what it asks the function to evaluate and what it reports.

Both classes retain safe, Cubical-compatible checking, fatal warnings and the controls on imports, postulates and replacement code. Keep foreign I/O entry points, provisional Cubical experiments and adverse fixtures separately inventoried outside both classes. Neither class may import them. Changes to either builtin list require explicit review. An audited module of either class declares no primitive and binds no builtin itself: otherwise it could take, say, `primForce` without importing `Agda.Builtin.Strict` ([CAF8](reports/REPORT-CAF8.md), section 8). Nor do its definitions use a module that it doesn't reach by its imports: Agda would let it write a number whose type only an earlier, unrelated module imports ([CAF9B](reports/REPORT-CAF9B.md), section 4). The same holds for definitions that Agda drops from the interface because nothing uses them. There the audit goes by the tokens of the source: numbers, texts, characters, `quote`, `quoteTerm` and `with … in` ([CAF10](reports/REPORT-CAF10.md), section 6).

[CA10F.Program](../agda/clients/CA10F/Program.agda) uses `primForce` to evaluate the count and sum while consuming answers. [CA10J.Program](../agda/clients/CA10J/Program.agda) uses that consumer. Accept both as executable support. Prefer narrow imports such as `using (primForce)`. The builtin forces weak head normal form. Forcing a pair alone does not force both fields.

Keep laziness at the source boundary. A client requesting a total may force its running sum. A client requesting the first answer should not compute that total as a side effect. The value equality provided by `primForceLemma` alone cannot establish unchanged demand, sharing, termination cost or space use. Any proposal to force evaluation inside search needs separate review against [§2](#2-preserve-demand-sharing-and-effects), including cuts, unused failures, repeated choices and the compiled observation. The permission to use Strict covers consumers only. It grants no exception to the core audit.

[CAF3](TASK-AGDA-AFTER-474.md#caf3) specifies the candidate check and its negative controls. Until integration, report the class of each root and distinguish a CAF2 core verdict from review of executable support.

## 7. Relate fuel to work without promising an oracle

A fuel index approximates a computation. A cost model assigns a price to specified operations. Neither determines in general how long an arbitrary relational query will take. Computational type theory supplies ways to express and prove bounds for particular algorithms and input modes. It cannot turn arbitrary search into a terminating decision procedure.

Separate three questions.

| Question | Suitable evidence |
| --- | --- |
| How much unfolding suffices along this successful derivation? | A demand function or induction on the derivation, related to the actual fuel convention |
| How much search work suffices to visit it? | A scheduling argument and bounds on competing work, branching and solver effort |
| When are all solutions covered? | A coverage or exhaustion theorem for the whole remaining space, possibly via a symbolic answer |

A useful experiment is addition on Peano numbers. For a fixed ground first argument, count each inspected successor and the terminal zero in an **abstract** cost model. This gives `C(0)=1` and `C(n+1)=1+C(n)`, hence `n+1` inspections. Relate it separately to [the existing demand lemmas](../KicsLean/SemLemmas.lean). The same recurrence does not price allocation, alias traversal, unification or the search for every decomposition. Do not report an inspection count as a fuel or wall-clock bound without a correspondence theorem.

Increasing fuel with a fixed node budget can miss a finite answer forever. A concrete starting schedule for finitely branching computations is to run stages with fuel, node budget and solver allowance each growing as `2^k`. This is a candidate, not a fairness proof. Show that every finite successful derivation has a stable finite demand, that its pending work is eventually visited and that replay or deduplication cannot discard it. Growing scalar bounds alone do not prevent starvation if a scheduler always favours an expanding left branch. Check conjunction as well as disjunction.

Prove persistence of already established instances under refinement. Prove separately when an exhaustive round permits early stopping, using the precise hypotheses of [SearchSound.lean](../KicsLean/SearchSound.lean). Preserve narrowing cuts, budget cuts and unresolved constraints independently. Keep explicit bounded recursion for the core. Structural or well-founded recursion with a clear measure remains useful. Prefer a fold or shared recursion scheme where it centralises a preservation proof.

## 8. What to require of a change

A contributor should be able to answer the following in a PR.

1. Which source observations and effect assumptions does this change preserve?
2. Which invalid states does the representation exclude by construction? Who validates the remaining invariants and proves preservation?
3. Where is the constructive algorithm, and which independent specification checks it?
4. Which counterexample would expose a loss of answers, sharing, scope or progress?
5. What can callers conclude when a proof, decision or search runs out of resources?
6. Can a different representation or hand-written proof satisfy the same interface?

Allow proof obligations to be discharged by generated lemmas, other automation or explicit proofs. Distinguish a checked proof, an unsupported feature, exhausted proof resources, an internal error and a checked counterexample. Never turn a tactic timeout into evidence of falsity. Require named release examples to retain their promised capabilities under CI.

Defer wholesale dependent indexing, a universal raw term encoding, arbitrary dependent logic variables, unbounded evaluation in the total core and formalisation of all Lean elaboration. Adopt a more complex abstraction when a concrete example and its proof obligations demonstrate the benefit.

## 9. Architectural integrity

For a significant decision about semantics, representation, a public interface or a proof obligation, include the following thought experiment in the decision record.

> If we were designing CLeaP from scratch today, knowing what we know now, what would we choose and why?

Keep the requirements, counterexamples, measurements and lessons learned. Imagine that no implementation or proof has yet been written. Include the current design among the candidates. A useful answer identifies a case that distinguishes them and says which invariant, observation or cost decides the issue. A few sentences usually suffice.

**Choose the design.** Rule out violations of the semantics and required guarantees. Compare the remaining alternatives on mathematical fit, conceptual simplicity, compositionality, extensibility and long-term maintenance. Include real constraints such as bounded resources and promised compatibility. Apply the same criteria to each alternative. A smaller diff, fewer proofs to edit or an earlier milestone cannot by themselves justify an architecture. Past investment carries no weight.

**Learn from the proofs.** When a proof breaks, ask whether its statement is still true. A counterexample to an old premise is a design finding. A proof that now needs unrelated hypotheses in every case may reveal a poor abstraction. The ongoing burden of those hypotheses matters even if the initial rewrite is easy. Conversely, replacing many proofs once may buy a simpler invariant for every future extension.

**Plan the transition.** Record the preferred design first. Then assess future migration work, regression risk and how to preserve guarantees at each step. If a real constraint forces an interim compromise, name the constraint, its consequences, the limits on what can be claimed, and a concrete trigger for removal or reconsideration. No interim step may claim a guarantee it cannot support.

### Retrospective application

Apply L23 to earlier decisions as their assumptions change or the affected component undergoes substantial revision. Start with decisions implicated by known counterexamples or imminent work. Reopen a known correctness issue immediately. A routine edit need not trigger a review of the entire system.

For each decision revisited, record the original assumption, the evidence now available, and whether to retain, revise or retire the choice. Link the outcome to the decision and its evidence in [TRACE](TRACE.md). If the earlier reasoning rested only on convenience, supply an independent justification or reopen the choice. The exercise can vindicate an existing design. See [the C3 review](REVIEW-55-61.md#applying-l23-to-c3-and-earlier-decisions) for examples.

## 10. Weakest sufficient assumptions

For each capability, state what its consumer must be able to conclude. Require only the laws needed to justify that conclusion. Keep stronger sufficient conditions available as separate lemmas or optional capabilities. This applies to the assumptions we impose on providers. Preserve every guarantee promised to clients.

**Review test.** Try to construct a provider that violates a proposed condition yet meets the guarantee. If it succeeds, identify the weaker law both implementations satisfy. If the stronger condition buys a distinct guarantee, name that guarantee and attach the condition there. A useful counterexample is enough to improve a contract without proving that a unique weakest formulation exists.

L24 and L13 answer independent questions. L24 asks *which property does the client need?* L13 asks *which data must the client be able to compute?* A proof of eventual delivery can live in `Prop`. A scheduler that calculates a sufficient budget needs an executable bound in `Type` and a proof that it suffices. An executable uniform fee cap meets the second test but excludes a policy that charges half of each share and still delivers any finite target. Conversely, a bare existence proof of a sufficient budget leaves the scheduler without a number to use.

See [the K2 recommendations](REVIEW-K2-DESIGN.md) for the delivery example and its consequences for scheduling and source translation.

## 11. Information hiding

**L25. Give each client the smallest interface that expresses what it needs.** A definition's public type, its equations, its body and its executable code convey different information. Decide which of these the client is entitled to use. Keep the rest private.

For example, a client proving `double n = n + n` by `rfl` depends on how `double` reduces. Replacing the body with `2 * n` can break the proof while preserving the mathematical function. If the client needs only the equation, export the theorem and prove it beside the implementation. If reduction itself is promised, expose it deliberately and test the computation. Preserve the witness computation required by L13.

L24 limits the laws a provider must satisfy. L25 limits the details a consumer can rely on. A library may require exactly the right laws and still expose enough implementation detail for every proof to depend on the wrong thing.

**Review test.** Replace an algorithm and its proof with a different implementation satisfying the same contract. Which clients now fail? For each failure either restore the boundary or document the additional guarantee. Include generated declarations, registered facts, instances and elaboration effects in the test where clients observe them.

## 12. Stable dependencies

**L26. Direct dependencies towards stable contracts.** The wider the use of a component, the stronger the reason to separate its stable responsibilities from frequently changing algorithms and inputs. Keep general correctness proofs independent of the particular generator where their statements permit it. Keep the generator independent of its catalogue of applications.

A changed generator can require regeneration even if its type is unchanged. A changed example should affect its own users and the whole-project checks that consume it. A new inventory entry should require reconsidering coverage, without making every generator depend on the inventory. An unchanged answer set alone does not justify reusing a stale audit, since the assumptions used to compute it can change.

**Review test.** Name one edit that must propagate and one that should stop. Identify the first consumer in each case and the dependency that explains it. Distinguish checking a new input, recompiling the checker and relinking an executable. Measure actual work when a widely used boundary moves. Record a toolchain limitation separately from a semantic dependency.

### Working conventions for L25 and L26

* Use Lean's explicit `module` system for migrated code and new files whose dependencies permit it. Prefer narrow internal imports. Reserve umbrella imports for convenience at the public entry point and for clients explicitly testing that entry point.
* Export names, equations and laws deliberately. Use `public import` for intended re-exports. Keep `@[expose]`, `import all` and compile-time imports as narrow as their consumers allow. Explain exceptional access at the boundary and record what would fail without it.
* Separate representations from their builders, private state from operations on it, and reusable fixtures from tests. Split files when this removes an actual dependency. Avoid a separate abstraction for every declaration.
* Give the lifter and auditor the access they need. If required implementation information is unavailable, reject the operation with an explanation. Never treat an inaccessible body as evidence of purity or absence of axioms.
* Keep global completeness checks independent of the list they check. Where a list changes frequently, prefer supplying it as input to a stable checker. Retain independent discovery and check for omissions.

The [migration brief](TASK-MODULES.md) applies these conventions to the current tree. They take effect as design rules now. Existing code migrates in dependency order.

## Further reading

* [Lean on propositions](https://lean-lang.org/doc/reference/latest/The-Type-System/Propositions/) and [Axioms and Computation](https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/) explain elimination, proof irrelevance, extensionality and choice.
* [Russell's paradox](https://plato.stanford.edu/archives/spr2026/entries/russell-paradox/), [Goguen and Meseguer on order-sorted algebra](https://homepage.cs.uiowa.edu/~fleck/181content/osa1.pdf) and [the HoTT book](https://homotopytypetheory.org/book/) address distinct foundational questions.
* [Pfenning on logical frameworks](https://www.cs.cmu.edu/~fp/public/papers/handbook00.pdf), [call-time choice and let-rewriting](https://arxiv.org/abs/1209.2617) and [certified semantics for relational programming](https://arxiv.org/abs/2005.01018) illustrate three approaches to specifying and executing judgements.
* [Type- and scope-safe syntax](https://arxiv.org/abs/2001.11001) and [CompCert's account of semantic preservation](https://compcert.org/man/manual.pdf) inform the source and translation boundaries.
* [Backtracking and interleaving](https://okmij.org/ftp/Computation/LogicT.pdf) and [A cost-aware logical framework](https://arxiv.org/abs/2107.04663) separate scheduling questions from cost specifications.

