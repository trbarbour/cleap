# Report: step 3 experiments (elaboration and generation)

14 December 2026 · brief: `doc/TASK-3x.md` · code: `Experiments/` (Lake library `Experiments`)

All five experiments have a result. Lean 4.25.0 accepts everything claimed below. It is checked by `lake build --wfail`, where every expected failure is pinned by `#guard_msgs`. `Experiments/Audit.lean` confirms mechanically that all **150 generated declarations** are structural and use no axioms. The existing checks pass unchanged: `lake test`, `scripts/check-forbidden.sh` and `scripts/test-checks.sh`. The text check and its self-test are extended as the brief requires.

The main results:

- A `logic def` is elaborated into a skeleton under the reserved namespace `LogicSkel` by a **scoped macro rule**. A scoped elaborator can't do this job.
- The surface is an **attribute**: `@[logic] def`, `attribute [logic] T` and `attribute [logic rigid] f`. It reserves no word, so existing code that uses `logic` as an identifier keeps working (finding 1, revised after review).
- Lifted types are generated for all nine types in the brief, including the nested and mutual ones. **Nothing had to be turned off for `SizeOf`.**
- The case-tree lifter lifts **all 15 functions in the table from `logic def` skeletons**, plus `coin`, `double`, a choice-site test and a higher-order client. It also lifts **11 core definitions**: `List.append`, `zip`, `zipWith`, `take`, `drop`, `foldl`, `map`, `filter`, `unzip`, `reverse` and `Nat.add`.
- The **design findings** below matter most: the flattening rule in D3 needed a correction, name resolution has two gaps, and D27 has consequences that the design doesn't mention yet.

## 1. Results

| Exp. | Item | Result | Evidence |
| --- | --- | --- | --- |
| X1 | `Logic.choice` (opaque, left-returning), `Logic.failed` and `Logic.free` (noncomputable opaque, `[Nonempty α]`) | Accepted | `Experiments/Placeholders.lean` |
| X1 | `<|>` inside `logic def` through a **scoped macro rule** | Accepted. Each occurrence gets a distinct site number | `X1/Choice.lean`, `#assert_choice_sites` |
| X1 | `<|>` through a **scoped elaborator** | **Fails.** The elaborator is never consulted (see finding 2) | `X1/Choice.lean`, last test |
| X1 | `<|>` outside `logic def` on `Option`; `(0 <|> 1 : Nat)` is still an error | Accepted (unchanged) | `X1/Choice.lean` |
| X1 | `decide` and `rfl` can't prove `Logic.choice 1 0 (fun _ => 1) = 0`; two site numbers aren't definitionally equal | Accepted (both proofs fail; errors pinned) | `X1/Choice.lean` |
| X1 | `<|>` on `Option` values and inside nested `do` blocks in a `logic def` | Accepted. Every occurrence becomes a logic choice | `X1/Choice.lean` (`optC`, `doC`) |
| X1 | `failed` at `Empty` | Rejected, as designed: `failed to synthesize Nonempty Empty` | `X1/Choice.lean` |
| X1 | `logic` as a reserved command keyword (global, non-reserved, scoped) versus an attribute surface | The **attribute surface** is accepted: `logic` and `rigid` stay identifiers, and other commands are unchanged. The keyword variants fail or reserve the word (finding 1) | `X1/Surface.lean` |
| X2 | Same namespace, `open`, qualified, across an import, mutual block, fewer arguments, a local shadowing a logic def | Accepted | `X2/Defs.lean`, `X2/Names.lean` |
| X2 | Same short name at two namespace levels | Accepted with a workaround: explicit open declarations reproduce innermost-first priority. Plain `simple` opens made it ambiguous | `X2/Names.lean` (`Inner.g`) |
| X2 | A logic def named like a root declaration or alias (`not`) | **Fails**: `ambiguous identifier not … [Bool.not, LogicSkel.X4.not]` (finding 3) | Run during X4; tests use `neg` |
| X2 | Error display | Type errors, unknown names and missing cases show user names. **Termination errors name the skeleton** (`LogicSkel.X2.e3`) | `X2/Names.lean` |
| X3 | `Bool`, Peano `N`, `List α`, `Prod α β`, `Color` (3 constructors), `Option α`, `Tree` with a `List Tree` field, mutual `Ev`/`Od`, structure `Pt` | Accepted: type, `NonDet` instance, `narrow` with arities, `embed`, inspection helpers | `X3/Types.lean` |
| X3 | Q5 (`SizeOf` on the nested type) | Accepted with nothing turned off. The old binary `Unit → T` node fails (finding 5) | `X3/Types.lean`, `OldShape` |
| X3 | Function-typed field, constructor named `fail`, indexed family, field of an unlifted type | Rejected with a message (intended restrictions) | `X3/Types.lean` |
| X4 | `not` (as `neg`), `and` (as `andB`) | Accepted | `X4/Skeletons.lean` |
| X4 | `append` | Accepted, polymorphic | ″ |
| X4 | `add`, `half` | Accepted. `half` flattened into the mutual auxiliary `half.A1` | ″ |
| X4 | `zip` | Accepted. The second argument goes through a fuel-indexed matcher with closures | ″ |
| X4 | `take`, `drop` | Accepted (closure matcher on the list) | ″ |
| X4 | lexicographic `compare` (as `lex`) | Accepted. Nested match on `cmpN x y` handled by a closure matcher inside a closure | ″ |
| X4 | `isEven` / `isOdd` | Accepted, mutual | ″ |
| X4 | `size` on `Tree` with `List Tree` | Accepted, mutual over the nested lifted type | ″ |
| X4 | `map`, `foldl` | Accepted with D27: function arguments are `Supply → A.L → B.L` (finding 9) | ″ (`map`, `foldl`, `negAll`) |
| X4 | `coin`, `double`, `twoCoins` (supply) | Accepted. Two occurrences of one site get different IDs; `double` shares its argument | ″ |
| X4 | Core `List.append`, `zip` (through `zipWith`), `take`, `drop`, `foldl`, `map`, `filter`, `replicate`, `reverse` (through `reverseAux`), `unzip`, `Nat.add` | Accepted | `X4/Core.lean` |
| X4 | Core `List.length` | **Fails**: `no lift for OfNat.ofNat` (`+ 1` is a literal and an instance) | `X4/Core.lean` |
| X4 | `List.unzip` with the brief's flattening rule | **Failed** (`fail to show termination … G k lvl tail`) until the rule was corrected (finding 6) | `X4/Core.lean`, comment |
| X4 | Compiler intermediate form (Q4) | Inspected, not used: missing for skeletons, types erased (finding 14) | `X4/IR.lean` |
| X4 | Sanity checks: ground = `embed` of the original, pull-tabbing, `fail`, narrowing, fuel 0 | Accepted, all by `rfl` (kernel reduction) | `X4/Skeletons.lean`, `X4/Core.lean` |
| X5 | `attribute [logic] f`, `attribute [logic rigid] f`, `#logic_tier f`, refusal of a silent tier change | Accepted | `X5/Tiers.lean` |
| X5 | Tier 1 attempts on `log2` (well-founded) and `Nat.lcm` (`/` through an instance) | Rejected with a message; no tier recorded | `X5/Tiers.lean` |
| Rules | Every generated declaration structural and axiom-free | Accepted: 150 declarations, audit G1–G3 | `Experiments/Audit.lean`, `AuditSelfTest.lean` |

## 2. Design findings

1. **`logic` needs no reserved word: the surface is an attribute.** A first version made `logic` a global command keyword. Tim's review of PR 9 pointed out that this breaks existing code that uses `logic` as an identifier. Four alternatives were then tested (`X1/Surface.lean` and scratch files):
   - **A global keyword** (`syntax "logic " … : command`) works, but every file that imports the library loses `logic` as an identifier. Rejected.
   - **A non-reserved command keyword** (`&"logic"`) keeps the identifier, but a command that ends in a term swallows the next line's `logic`: `example … := rfl` followed by `logic def coin …` parses as `rfl logic`. Rejected, because the failure depends on the preceding command.
   - **A scoped keyword** (`scoped syntax "logic " …`, active after `open Logic`) works. Lean's token table is scoped, so the word is reserved only where the namespace is open, but there it still breaks identifiers named `logic`. Kept as the fallback.
   - **An attribute surface works and reserves nothing. It is now used.** The forms are `@[logic] def f …`, a `mutual` block whose members all carry `@[logic]`, `attribute [logic] T` (lifts a type), `attribute [logic] f` (tier 1, lifts a function) and `attribute [logic rigid] f` (tier 2). The `attr` category reads a leading identifier-like atom without reserving it, which is why `simp` isn't reserved either. So `logic` and `rigid` stay identifiers, tested in a file that imports the whole surface. Command elaborators for Lean's `declaration`, `mutual` and `attribute` kinds see these forms first and throw `unsupportedSyntax` for anything without `logic`, so every other command reaches Lean's own elaborator unchanged (tested: `@[simp]`, `attribute [local simp]`, plain `mutual`). D6 still holds, because the declaration is rewritten into its skeleton before Lean sees it, and no plain `f` is declared. `logic` is never registered as a real attribute, so a use that no interceptor takes fails with Lean's own error. Misuse is rejected with a message: another attribute next to `logic`, `local` or `scoped logic`, `@[logic rigid] def`, `@[logic] theorem`, a `mutual` block that mixes the two kinds, and `rigid` on a type. An attribute surface also lets groups use Lean's own `mutual` block, so the separate `logic mutual … end` form is gone.

   The cost is one more elaborator tried on every declaration and `attribute` command in importing files. It does a constant-time check of the attribute list. Several elaborators for one syntax kind, tried newest first with `unsupportedSyntax` falling through, is a documented extension point (`KeyedDeclsAttribute`). Proposal: state the attribute surface in *Surface*.
2. **D7's "scoped elaboration rule" has to be a scoped *macro* rule.** Term elaboration expands macros before it tries elaborators (`Lean.Elab.Term.elabTermAux`). The core `<|>` macro always applies, so a scoped `elab_rules` for `<|>` is never consulted. This was tested: the elaborator's log line never appears. The macro takes priority because the newest matching macro is tried first. The site number is a fresh macro scope. It is unique within the module, but not stable when earlier lines change. That doesn't matter, because sites only need to be distinct, and lifting numbers IDs from the supply anyway.
3. **Skeleton name resolution (Q13) has two gaps.** Skeletons live at `LogicSkel.<public name>`. Logic bodies see them through open declarations that `logic def` adds while elaborating.
   - Plain `simple` opens of every namespace prefix make a name ambiguous when it exists at two levels (tested). The experiment instead adds one *explicit* open per logic def and per prefix, innermost first, which reproduces Lean's priority among skeletons.
   - Opens can't outrank root declarations or aliases. A `logic def not` in namespace `X4` is ambiguous with the root alias `not` inside logic bodies, while plain Lean would prefer `X4.not`. Likewise, a plain declaration in the current namespace hides a skeleton with the same name.

   **Proposal:** the real generator should resolve identifiers itself, before elaboration. That means a syntax pass over the body that applies Lean's rules with skeletons in place of their public names and leaves bound variables alone. Failing that, reject a `logic def` whose short name already resolves to a plain declaration. The open-declaration list also grows with the number of logic defs.
4. **Errors mostly look right.** Type errors, unknown identifiers and missing cases show user names, because the pretty printer shortens skeleton names through the same open declarations. Termination failures name the skeleton (`LogicSkel.X2.e3`), and so does `#print`. Proposal: rewrite `LogicSkel.` prefixes in messages from a `logic def`.
5. **Q5 needs no workaround; the statement in *Lifted types* is outdated.** With the n-ary node `choice (i) (ars) (alts : Nat → T)`, the stock `inductive` command builds `Tree.L` (nested through `List.L`) with its `SizeOf` instance and theorems. The earlier failure comes from a `Unit → T` field in the *container* type of a nested occurrence: `failed to generate sizeOf theorem for TA.node`. A `Nat → T` field doesn't trigger it in either position (tested). Proposal: remove "the generator turns that instance off". `genSizeOf` stays on.
6. **D3's two transformations are not enough. The flattening rule needs a condition.** The design flattens nested patterns into auxiliaries and gives every match on a non-argument its own matcher. `List.unzip` (`(a, b) :: t ↦ match unzip t with …`) shows the gap. Its pair pattern is nested in the structural argument, so it was flattened into an auxiliary on the head. The recursive call `unzip t` then sat in that auxiliary, and `t` is not below the head, so Lean rejected the group. The rule that works on everything here is:
   - a case-tree node on a field of the structural argument is flattened into a mutual auxiliary **only if every recursive call below it is on its own sub-fields**, counting calls hidden in `match` scrutinees;
   - every other node becomes a fuel-indexed matcher whose leaves are closures built in the caller. That covers nodes on another argument, on a call's result, or on a field whose subtree recurses elsewhere. Recursive calls then stay under the caller's structural match.

   One converse case isn't handled. If a node's subtree recurses both on its own sub-fields and on a sibling, neither placement is structural. It would need the original's `below` structure, or restarting. No example in the brief has this shape.
7. **The source for tier 1 is the pre-definition, not the kernel term (D8, Q4).** Lean keeps the body of every structurally recursive definition before `brecOn` compilation, with matchers, direct recursive calls and the position of the structural argument (`Lean.Elab.Structural.eqnInfoExt`). It does so for imported core definitions too. Reading it avoids both `brecOn` and equation lemmas. Each matcher's case tree is then recovered by unfolding the matcher to its `casesOn` applications. Proposal: D8 should name this source.
8. **The fuel shape passes the current fuel level, not callee functions.** `f.G` takes one continuation per unit of its group and `lvl : Nat`, and calls other lifted functions as `g.L lvl …`. This is equivalent to the design's `g (h : U.L → V.L)` and much simpler to generate. The continuation of each unit takes all of that unit's other arguments, as `add`'s does in the prototype.
9. **D27 has consequences the design doesn't state.**
   - Function-typed parameters lift to `Supply → A.L → B.L`, and each application gets its own supply site.
   - A function that only *passes* a function on needs a supply too, because its callee applies the function with a supply. `List.zip = zipWith Prod.mk` creates no choice, but `zip.L` takes a supply. Determinism analysis (D11) must count function arguments.
   - A constant or constructor applied to fewer arguments than it takes is eta-expanded into a supply-taking lambda.
   - A lifted function value fixes its fuel level where it is created (`fun s b => neg.L lvl b`). The design doesn't say whether function values take fuel at application, and these experiments chose the level at creation.
10. **Supply sites behave as specified.** Each placeholder or supply-taking call in a body gets `Supply.site n s`, with `n` unique in the generated group. `twoCoins = add coin coin` gives its two coins different IDs, and `double coin` shares one. This addresses the `coin + coin` case of REVIEW-2B section 10 for generated code. The general source-level freshness argument it asks for is still open.
11. **Instance arguments.** `NonDet (T.L α)` needs nothing of `α`. `narrow` needs `[NonDet α]` for each parameter, to build element holes. A generated function may take `[NonDet α]` only for type parameters that occur in its own signature. `zipWith`'s matcher doesn't mention `α`, and an extra `[NonDet α]` there left instance resolution stuck (tested). A later normalisation class will have the same rule.
12. **Numbers, literals and instance-based arithmetic have no tier 1 lift from case trees.** `List.length` (`+ 1`), `Nat.lcm` (`/`) and anything else using `OfNat` or `HAdd` fail by design. Unary `Nat.L` was used here only to exercise case trees. This confirms that D9's native numbers come before most of the library.
13. **"Match lifted values only through `NonDet`" (TASK-3x, Prelude) can't be met literally.** A class can build the extra nodes, but code can't pattern-match through a class. The experiment confines every mention of the extra constructors to one generator module, `Experiments/Meta/Shape.lean`, which also emits the pull-tabbing alternatives. Changing the node shape then means changing that module, plus `narrow`. If generated code must not name the constructors at all, each type would need a generated eliminator, at some cost to readability and reduction.
14. **Q4: the compiler's intermediate form is not a workable primary source.** The base-phase LCNF exists for imported definitions. It has explicit `cases`, direct recursion, no proofs, and instances already resolved (`List.length` uses `Nat.add` and a literal). But:
    - it doesn't exist for `noncomputable` declarations, so it can't serve skeletons;
    - it erases type arguments (`@List.nil _`);
    - it is optimised output: `take`'s `[] ↦ []` branch returns its input.

    Lifting from it would also tie the lift to the compiler rather than to the kernel-checked definition.
15. **Tier bookkeeping.** A failed `attribute [logic] f` must record no tier. The first version recorded one, and that was fixed. Well-founded definitions are detected (`WF.eqnInfoExt`) and rejected with a pointer to `attribute [logic rigid]` (D20).

## 3. Answers to open questions

- **Q4 (source for tier 1):** the matchers' case trees, read from the structural pre-definition (finding 7), for both skeletons and existing definitions. Experiment 4 compared the sources:
  - **Auxiliary definitions:** these are matchers. They are unfolded, and their case trees are inlined when a right-hand side is itself a `match`.
  - **`brecOn`:** never read.
  - **`implemented_by` and `@[csimp]` variants:** never seen. The definition is lifted, not its implementation.
  - **Universe polymorphism:** lifted at `Type`, with levels set to 0.

  The intermediate form was inspected and rejected as a primary source (finding 14). It would be worth reconsidering only as a normaliser for instance-heavy bodies.
- **Q5 (`SizeOf`):** not needed with the n-ary node (finding 5). Nothing else relied on it: the generated lifts are structural (`brecOn`) and never fall back to well-founded recursion. The audit's G2 confirms this for all 150 declarations.
- **Q11 (default tier), proposal:** a `logic def` is always tier 1; its body is written for logic mode, and a failure is a compile error. For an existing definition with no declaration, **use tier 2 as the default once it exists**, and make tier 1 opt-in with `attribute [logic] f`. Until tier 2 exists, using an undeclared existing function should be an error that names it and suggests `attribute [logic] f`. "Tier 1 where it lifts", the design's candidate, makes the tier depend on the recursion form. D20 forbids exactly that, since a library refactoring would change answers. Rigid lifting doesn't depend on the recursion form. Automatic tier 1 lifting failed in these cases from X4 and X5:
  - well-founded recursion (`log2`);
  - literals and instance arithmetic (`List.length`, `Nat.lcm`);
  - names clashing with root declarations (`not`);
  - before the corrected rule, `List.unzip`.
- **Q13 (skeleton names):** a reserved namespace (`LogicSkel.<public name>`) plus `skeletonExt` works across namespaces, `open`, qualified names, imports, mutual blocks, application to fewer arguments and shadowing locals. Explicit open declarations are needed for innermost-first priority. Two gaps remain: root declarations and aliases, and plain declarations with the same name (finding 3).
- **D7 (scoped mechanism):** a scoped macro rule in the namespace `Logic.Surface`, which `logic def` opens (`open Logic.Surface in`). The site number is a fresh macro scope. A scoped elaborator doesn't work (finding 2).

## 4. Choices made

| Choice | Why |
| --- | --- |
| Skeleton of `A.f` is `LogicSkel.A.f`, declared as `_root_.LogicSkel.A.f` | Qualified references (`Lib.add`) then resolve through one open declaration; mirrors the public name |
| `@[logic] def` accepts only `def`, with an optional doc comment; other modifiers and attributes are rejected | Small and reversible |
| Groups use Lean's own `mutual` block, and every member must carry `@[logic]` | The attribute surface makes a separate group form unnecessary (finding 1) |
| A `logic def` may not reuse the name of a plain declaration | Avoids silent shadowing (finding 3) |
| `@[logic] def` only elaborates; lifting is `attribute [logic] f`, which also declares tier 1 | One entry point for both sources, and X5's command does the lifting |
| `attribute [logic] T` generates the whole mutual group; generated commands are elaborated at the root namespace | `_root_.T.L` can't refer to the type being declared (tested), so plain absolute names are used at the root |
| Lifted types take parameters `(α : Type)`, at universe 0 | The design's lifted types are in `Type` |
| `embed` is defined with the recursor, so it is `noncomputable` | Uniform for nested and mutual types; it is used only in kernel-checked tests |
| `T.L.choice?` and `T.L.branch` are generated for the tests | Lets tests observe pull-tabbing without search |
| `NonDet.choice` is n-ary per TASK-2c G1; `Exp.choice2` builds `ars = [0, 0]` | Matches the node step 2c is moving to |
| Generators emit syntax and let Lean elaborate it | Lean then builds `brecOn` and matchers, and the kernel checks the result (D5) |
| Hygienic identifiers for generated binders, preresolved identifiers for existing constants | No capture of or by user names |
| Fuel level passed as `lvl : Nat`; continuations take all of a unit's other arguments | Finding 8 |
| Matcher closures with no variables take `Unit` | Keeps them suspended under strict evaluation |
| Supply site numbers are unique per generated group, not per body | Simpler, and stricter than needed |
| Supply needed: placeholders, supply-taking callees, function-typed parameters | Finding 9 |
| Core `Nat` lifted as unary `Nat.L` in `X4/Core.lean` only | Exercises `take` and `drop`; D9 replaces it later |
| IR (Q4) inspected, not lifted from | Finding 14 made a generator from it pointless for skeletons |
| Text-check exemption: `Meta/LiftFun.lean`, `Meta/LiftType.lean`, `Meta/Audit.lean` by name; the script fails if a listed file is missing | Brief: an explicit list, not a blanket exclusion |
| Generated-code audit as a Lean command (`#audit_generated`) over `generatedExt`, with a pinned count and a self-test | Checks exactly the recorded declarations; runs in `lake build` |
| `doc/CHECKS.md` updated (C1 scope, C4, new C5, library row) | Documents the extended checks; no other file under `doc/` changed |

## 5. Recommendations for the real generator

**Architecture.** The experiment's split worked and is worth keeping:

- *Surface*: the `logic` attribute interceptors, scoped macro and skeleton elaboration;
- *Names*: identifier resolution; replace the open-declaration approach (finding 3);
- *Types*: lifted types, instances, `narrow`, `embed`;
- *CaseTree*: recover trees from the structural pre-definition and matchers;
- *Plan*: flatten or use a closure matcher, per finding 6;
- *Lift*: expressions, supply sites and D27;
- *Shape*: the only module that knows the extra constructors;
- *Audit*: generated code must be structural and axiom-free.

Emit syntax and let Lean elaborate it, rather than building kernel terms directly. Structural recursion compilation then comes for free, and the kernel checks the result.

**Per type.** Emit:

- `T.L` with the n-ary node;
- `instance : NonDet (T.L α)` with no instance arguments;
- `T.L.narrow` with `[NonDet α]` and one branch per constructor;
- a *structural, computable* `embed` for runtime use. The recursor-based one can't be compiled. A structural one needs auxiliaries for nested occurrences, like `size` and `sizeList`;
- later, `Normalize`, `=:=` and `sem` from step 2c.

**Per function or mutual group.**

- `G` for each unit (members, flattened auxiliaries), taking all the group's continuations, `lvl`, `[s]`, its arguments, and the structural argument last.
- `L` fuel wrappers in a mutual block. A member's `L` takes the original argument order.
- One fuel-indexed matcher group per node that can't be flattened, with closures as leading parameters.
- Supply sites; function arguments as `Supply → …`.
- `[NonDet α]` only for type parameters in the signature.
- Later, the adequacy and monotonicity lemmas.

**Lean internals relied on, and how stable they look.**

- `Lean.Elab.Structural.eqnInfoExt` and `EqnInfo.value` / `recArgPos` / `declNames`: **internal, and recently changed** (`fixedParamPerms` replaced `numFixed`). This is the biggest risk. Fallback: re-derive the pre-definition from the matcher-based unfolding equation (`f.eq_def`), which is public but needs the recursive call shape restored.
- `WF.eqnInfoExt`: internal, used only to detect well-founded definitions.
- `matchMatcherApp?`, matcher definitions compiled to `casesOn`, `isCasesOnRecursor`: stable for years.
- Macro precedence and scoped `macro_rules`, `OpenDecl`, `resolveGlobalName`: stable.
- The LCNF API (`getDeclAt?`, `ppDecl'`): internal, used only for the Q4 inspection.

**Next steps.** Fix name resolution (finding 3), then add the step 2c pieces (`=:=`, `sem`) to the type generator once 2c lands. Lift literals and arithmetic through D9 before attempting more of the library.

## 6. Traceability

| Requirement or decision | Where exercised |
| --- | --- |
| L1 (conservative): `<|>` unchanged outside logic mode; no reserved word, other declarations unchanged | `X1/Choice.lean`, `X1/Surface.lean` |
| L3, L9 (structural, kernel-checked, no axioms) | `Meta/Audit.lean`, `Audit.lean` (G1–G3), `AuditSelfTest.lean` |
| L5, D1 (call-time choice, pull-tabbing) | `X4/Skeletons.lean` (`double`, pull-tab checks) |
| L8 (lift existing definitions) | `X4/Core.lean` |
| D2 (lifted types, n-ary node) | `Meta/LiftType.lean`, `X3/Types.lean` |
| D3 (fuel, matchers, flattening) | `Meta/LiftFun.lean` (`planNodes`, `closureMatcher`), finding 6 |
| D6 (skeletons, opaque placeholders) | `Placeholders.lean`, `Meta/LogicDef.lean`, `X1`, `X2` |
| D7 (scoped choice) | `Meta/LogicDef.lean` (`Logic.Surface`), finding 2 |
| D8 (case trees) | `Meta/LiftFun.lean` (`walkCases`, `matcherTree`), finding 7 |
| D11 (supply, determinism analysis) | `Meta/LiftFun.lean` (`siteSupply`, `needsSupplyExpr`), `twoCoins` |
| D20 (tiers, no silent change) | `Meta/Tier.lean`, `X5/Tiers.lean` |
| D27 (function values take a supply) | `map`, `foldl`, `negAll`, `List.zip`; finding 9 |
| Q4, Q5, Q11, Q13 | Section 3 |
| TASK-3x Rules (text check, audit) | `scripts/check-forbidden.sh`, `scripts/test-checks.sh`, `doc/CHECKS.md` C5 |

## Proposed changes to DESIGN.md

- *Surface*: the `logic` attribute surface, so no word is reserved (finding 1).
- *Elaboration* and D7: "a scoped macro rule" instead of "a scoped elaboration rule" (finding 2).
- *Elaboration* and Q13: skeletons at `LogicSkel.<name>`; name resolution done by the generator (finding 3).
- *Lifted types* and Q5: drop "the generator turns that instance off" (finding 5).
- *Strictness and termination* and D3: the flattening condition and the closure-matcher fallback (finding 6).
- D8 and Q4: the source is the structural pre-definition plus matcher case trees; the IR is rejected as a source (findings 7, 14).
- *Lifted functions* and D27: function arguments make a function take a supply; under-applied constants are eta-expanded; function values capture the fuel level (finding 9).
- Q11: the default in section 3.
