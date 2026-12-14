# Report: step 3y (surface, sharing, names)

14 December 2026 · brief: `doc/TASK-3y.md` · code: `Cleap/` (Lake libraries `Cleap`, `CleapTests`, `CleapCompat`)

All four parts of the brief are done, in its order, and every acceptance criterion is met. `lake build --wfail` succeeds with the three new libraries. Every expected failure is pinned with `#guard_msgs`. `Cleap/Tests/Audit.lean` confirms mechanically that all **285 generated declarations** are structural and axiom-free. The existing checks pass, extended to `Cleap/`: `lake test`, `scripts/check-forbidden.sh` and `scripts/test-checks.sh`. There is also a new check, `scripts/check-compat.sh` (C6). Nothing under `KicsLean/` or `Experiments/` was edited.

The main results:

- **Sharing (Y1).** All twelve rows of the sharing table pass under call-time enumeration, including Y1.7 and Y1.8 with `h` both as a logic definition and let-bound. The duplication that the step 3x review found came from **the lifter's own `headBeta`**, not from Lean (Q16). Two further sharing bugs, outside the table, were found and fixed (findings 2 and 3).
- **Surface (Y2).** `@[logic] def` works with no reserved word, and `@[logic, simp]` puts `simp` on the lifted declaration. The tier attributes `logic_narrowing` and `logic_rigid` are ordinary attributes, so they reserve nothing either. `deriving Lifted` generates a structural, computable `embed`. S1–S5 pass.
- **Names (Y3).** Stubs pass every case, including the two that failed in step 3x: a logic `not` in a namespace, and a plain declaration with the same short name. Messages show the user's names, termination errors included. **The restriction on reusing names is dropped.** The cost is linear in the number of visible logic definitions: 6 ms per definition with 10 visible, 24 ms with 100 and 171 ms with 1,000. Stubbing only the names mentioned in a body is implemented as an option, at 4.5–14 ms.
- **Recursion shapes (Y4).** `half`, `List.unzip`, `mixed` and its scrutinee variant are accepted as structural, axiom-free and equal to `embed` of the original. A sibling call is suspended **once per occurrence**, not once per distinct call (finding 4).
- **Regression (Y5).** Every X3 type and X4 function, including the 13 core definitions, was regenerated through the new surface with the same checks. `not` and `and` now keep their names. Only `List.length` and `lengthOf` still fail, as before and for the same reason (D9).

## 1. Results

| Item | Result | Evidence |
| --- | --- | --- |
| Y1.1 `(fun x => add x x) coin` | Passed: 0, 2 | `Tests/Sharing.lean` |
| Y1.2 `let f := add coin; (f 0, f 0)` | Passed: (0, 0), (1, 1) | ″ |
| Y1.3 captured `let c := coin` | Passed: as Y1.2 | ″ |
| Y1.4 `fun x => add coin x` (control) | Passed: all four pairs | ″ |
| Y1.5 `(fun x => (x, x)) coin` | Passed: equal pairs only | ″ |
| Y1.6 `(fun _ => 1) failed` | Passed: 1 | ″ |
| Y1.7 `let g := h 0; (g 0, g 0)`, `h` a logic definition, then let-bound | Passed: equal pairs only, both ways | ″ (`y7`, `y7l`) |
| Y1.8 `(h 0 0, h 0 0)`, both ways | Passed: all four pairs, both ways | ″ (`y8`, `y8l`) |
| Y1.9 a choice between functions | Passed: (0, 0), (1, 1) | ″ |
| Y1.10 `let f := fun _ => coin; add (f 0) (f 0)` | Passed: 0, 1, 1, 2 | ″ |
| Y1.11 `map (add coin) [0, 0]` | Passed: [0, 0], [1, 1] | ″ |
| Y1.12 `map (fun x => add coin x) [0, 0]` | Passed: all four lists | ″ |
| Q16 | Answered: Lean keeps every redex and `let`. No failing case to pin (section 3) | `Tests/Q16.lean` |
| Extra: redexes inside `match` alternatives of a recursive definition; an expression discriminant used whole | Passed (finding 3) | `Tests/Q16.lean` |
| Y2 `@[logic] def`, `mutual` groups | Passed | `Tests/Sharing.lean`, `Tests/Names.lean` |
| Y2 `@[logic]` on `theorem`, `instance`, `abbrev`, `opaque` or `structure`; a partly marked `mutual`; `local logic` | Rejected with a message, and nothing is declared | `Tests/Surface.lean` |
| Y2 tier attributes, `#logic_tier`, refusal to change a tier, failed derivation records nothing | Passed | ″ |
| Y2 call of a tier 2 function from a logic body | Error naming it. It doesn't suggest tier 1 | ″, `Tests/RegressCore.lean` |
| Y2 `deriving Lifted`, `deriving instance Lifted for …` | Passed: type, `NonDet`, `narrow`, structural computable `embed`, `Lifted` instance | `Tests/RegressTypes.lean`, `Tests/Basic.lean` |
| Y2 placeholders and the scoped `<\|>` | As in X1 | `Cleap/Placeholders.lean`, `Meta/Surface.lean` |
| Y3 direct and mutual recursion | Passed | `Tests/Names.lean`, `Tests/Sharing.lean` |
| Y3 a logic `not` inside a namespace (root clash) | Passed: resolves to `Neg.not`, as plain Lean does (control included) | `Tests/Names.lean` |
| Y3 an alias (`export`) versus an inner logic definition | Passed: as plain Lean (control included) | ″ |
| Y3 a plain declaration with the same short name in the current namespace | Passed: resolves to the plain one, as plain Lean does | ″ |
| Y3 the same short name at two namespace levels | Passed: innermost wins. No workaround needed now | ″ |
| Y3 a local shadowing a logic definition; `open`; qualified; across modules; fewer arguments | Passed | ″, `Tests/NamesDefs.lean` |
| Y3 messages: type errors, unknown names, missing cases, **termination errors** | Passed: user names in all four (REPORT-3x finding 4 fixed) | ″ |
| Y3 cost with 10, 100 and 1,000 visible definitions | Measured (section 3) | `scripts/stub-cost.sh` |
| Y4 `half` | Passed: flattened | `Tests/Shapes.lean` |
| Y4 `List.unzip` (core, and as a logic definition) | Passed: flattened with `unzip t` suspended | ″ |
| Y4 `mixed` | Passed: flattened with `mixed r` suspended | ″ |
| Y4 `mixed` with the sibling call in a `match` scrutinee | Passed | ″ (`mixedScrut`) |
| Y4 two occurrences of one sibling call | Passed: two independent calls (0, 1, 1, 1, 2, 2, 2, 3); through a `let`: one call (0, 1, 2, 3) | ″ (`tw`, `tw2`) |
| Y5 X3 types: `Bool`, `N`, `List`, `Prod`, `Color`, `Option`, nested `Tree`, mutual `Ev`/`Od`, structure `Pt` | Passed, same checks; `embed` now computable (`#guard`) | `Tests/RegressTypes.lean` |
| Y5 X3 rejections: function field, `fail` constructor, indexed family, unlifted field | Rejected with a message | ″ |
| Y5 X4 functions: `not`, `and`, `append`, `add`, `half`, `zip`, `take`, `drop`, `cmpN`, `lex`, `isEven`/`isOdd`, `size`/`sizeList`, `map`, `foldl`, `coin`, `double`, `notAll`, `twoCoins` | Passed, same sanity checks (ground = `embed` of the skeleton, pull-tabbing, `fail`, narrowing, fuel 0, supply sites) | `Tests/RegressFuns.lean` |
| Y5 X4 core: `List.append`, `take`, `drop`, `foldl`, `map`, `filter`, `replicate`, `zipWith`, `zip`, `reverseAux`, `reverse`, `unzip`, `Nat.add` | Passed | `Tests/RegressCore.lean`, `Tests/Shapes.lean` |
| Y5 X4 core `List.length`, `lengthOf` | Failed, as in step 3x: `OfNat.ofNat` is tier 2, no lift (D9) | `Tests/RegressCore.lean` |
| S1 `def logic`, `fun logic => logic`, a field `logic` | Passed | `Tests/Surface.lean` |
| S2 `<\|>` on `Option` outside; `(0 <\|> 1 : Nat)` | Unchanged; still an error | ″ |
| S3 import-only compatibility | Passed: identical pinned `#print` and `#check` output with and without `import Cleap` | `CleapCompat/`, `scripts/check-compat.sh` |
| S4 `@[logic] theorem`, a partly marked `mutual`, a second tier declaration | Rejected with a message | `Tests/Surface.lean` |
| S5 `@[logic, simp] def` | Passed: `simp` unfolds `two.L`; without it, the same `simp` makes no progress | ″ |
| Review regressions R1–R11 (pull request review) | Passed: each failed before its fix (finding 12) | `Tests/Review.lean` |
| Audit: every generated declaration structural and axiom-free | Passed: 285 declarations; the audit's self-test rejects well-founded recursion and an axiom | `Tests/Audit.lean`, `Tests/AuditSelfTest.lean` |

## 2. Design findings

1. **The sharing rules are right, and with the additions below they are complete for every pattern tested. The step 3x violation came from the lifter's own reductions.** The experiments' lifter called `headBeta` in three places: when unfolding a matcher, at every case-tree leaf, and at the start of `liftExpr`. `headBeta` reduces every head redex, so a source redex `(fun x => add x x) coin` became `add coin coin` before any sharing rule applied. The rule "reduce only administrative lambdas, only on variables" is implemented as `CaseTree.betaVarsWith`. A first version also admitted any *constant* as an argument, so that `fun _ => b` applied to `()` would reduce. That reproduced the bug: `coin` is a constant, and Y1.1 gave 0, 1, 1, 2. The working rule admits variables, sorts, constructors and `Unit.unit` (which is a definition, not a constructor). **Proposal:** the design should say "variables and constructors", not "variables".
2. **An expression discriminant must be bound once.** The experiments turned `match e with …` into a local `d` and then substituted `e` back for `d` wherever a branch mentioned it, for example a pattern variable bound to the whole discriminant: `match coin with | m => (m, m)`. That duplicates `coin`. Now the matcher's case tree carries `bindDiscr d t`, lifted as `let d := e'` where the `match` is. Test: `disc2` gives (0, 0), (1, 1). The design's rule list doesn't mention discriminants. **Proposal:** add "a `match` on an expression binds it once".
3. **Function values take one supply per arrow; a definition takes one per group.** `A → B → C` lifts to `Supply → A.L → Supply → B.L → C.L`. A lambda's body takes its sites from the supply of its *innermost* arrow, so each full application allocates afresh and a partial application allocates nothing. A definition `f.L lvl s x₁ … xₙ` takes one supply for its leading lambdas, and anything it returns after a `let` or `match` is a function value. This **differs from step 3x**, where `foldl`'s function was `Supply → β → α → β`, and **refines the design**, whose "`A → B` lifts to `Supply → A.L → B.L`" doesn't say what happens to curried types. The per-arrow form is forced: a type doesn't reveal how a value's lambdas were grouped, and `map (add coin)` must work whether `add` is grouped or not.
4. **A choice between functions is a pointwise `NonDet` instance on `Supply → α → β`** (`Cleap.instNonDetFun`). `choice i ars alts` at a function type is `fun s x => choice i ars (fun k => alts k s x)`, with the ID fixed when the choice is built. Re-evaluating `alts k s x` on each application is harmless: IDs come from fixed supplies, so repeated evaluation gives the same IDs and therefore the same decisions. That makes "eta-expanded" in D27 a library instance, not a code-generation rule. `free` at a function type has no meaning and is rejected.
5. **The suspended-sibling rule needs "per occurrence".** D3 says a sibling call is "passed to the auxiliary as a suspended argument built in the caller". If two occurrences of the same call `tw r` share one suspension, they share a supply site, and call-time choice is lost: `2·c₁ + c₂` instead of `c₁ + c₂ + c₃` (test `tw`). Each occurrence now gets its own suspension. A call that the source shares through a `let` stays one call (test `tw2`). A sibling is any call whose arguments use only locals bound outside the node, and that has no loose bound variables. **Proposal:** add "one suspension per occurrence" to D3.
6. **Point-free definitions.** `List.zip := zipWith Prod.mk` would lift to a definition that returns a function value. The generator eta-expands a definition's body only when it is an under-application whose arguments are values (variables, lambdas, types, constructors, partial applications of lifted functions). Then nothing is bound, so sharing can't change. `def addTwo : N → N := add two` is *not* expanded, since `two` is a call. It lifts to `addTwo.L lvl : Supply → N.L → N.L`. Not in the design; recorded as a choice.
7. **The declaration-elaborator approach is robust in use, and depends on five internals.** A logic definition is elaborated as written, *at its public name*, with stubs. Then:
   - the structural pre-definition (`Structural.eqnInfoExt`) and its matchers are read;
   - the environment is restored;
   - the matchers are re-added under `LogicSkel.…` names, with their `MatcherInfo` (`Match.Extension.addMatcherInfo`) and reducibility;
   - the skeletons are declared from the renamed pre-definitions by Lean's own `addPreDefinitions`, so they are compiled by structural recursion again.

   The internals:

   | Internal | Used for | Stability |
   | --- | --- | --- |
   | `@[command_elab]` on `declaration` and `mutual`, `throwUnsupportedSyntax` | Interception | Documented extension point; stable |
   | `Structural.eqnInfoExt`, `WF.eqnInfoExt` | Pre-definitions, rejecting well-founded recursion | Internal; changed recently (REPORT-3x) |
   | `addPreDefinitions` | Declaring skeletons | Internal; its signature gained a `docCtx` argument in recent versions |
   | `Match.Extension.getMatcherInfo?` / `addMatcherInfo` | Moving matchers | Internal but long-lived |
   | `liftCommandElabM`, `registerBuiltinAttribute`, `registerDerivingHandler` | Tier attributes, `deriving Lifted` | Public |

   The main risk is `addPreDefinitions`. If it changes, the fallback is to elaborate the skeleton a second time from the source syntax, at `LogicSkel.P`, with every identifier rewritten to the constant it resolved to in the first pass (read from the info trees).
8. **Shapes the surface now rejects with a message:** auxiliary recursive definitions (`where`, `let rec`), whose renamed auxiliaries would need lifts of their own; named patterns `m@p`, whose equation discriminant has type `Eq`, which can't be lifted; and a *recursive* definition whose root `match` also has an expression discriminant. All three are small extensions for a later step.
9. **Attributes on the lifted declaration.** `simp` works (S5). Copying other attributes is right for attributes about unfolding or inlining (`inline`, `reducible`, `simp`). It is wrong for attributes that claim a relation to the *plain* type: `instance` (the lifted declaration has another type), `csimp` (needs an equation between plain functions), `export`, `extern`, `implemented_by` and `match_pattern`. Only `simp` is tested. **Proposal:** keep an allow-list (`simp`, `inline`, `reducible`, `irreducible`) and reject the rest with a message.
10. **The placeholders keep the experiments' names** (`Logic.choice`, `Logic.Surface`), as the brief asks. So `Cleap` and `Experiments` can't be imported into one module.
11. **`narrow` agrees with `KicsLean`'s hand-written ones.** See section 5.
12. **Review of the pull request found twelve generator defects, all fixed and pinned in `Tests/Review.lean`.** Eleven came from the automated review and one was found while reproducing them. (R1) A suspension made for one auxiliary wasn't forwarded to an auxiliary nested below it, so a sibling call two patterns deep was unbound. (R2) An under-application took the callee's whole type as missing, past its first lambda group, so `let f := h; f .zero` mistyped. (R3) Calls dropped implicit *value* arguments, which the lifted declaration takes explicitly. A body that is a bare variable also failed (a type was inferred outside the local context). (R4) Renaming replaced a plain declaration that later took a logic definition's public name with the logic skeleton, a silent wrong answer. (R5) A call with more arguments than the callee's first lambda group needed a supply that the caller didn't take. (R6) An under-applied constructor dropped its implicit fields, as R3 did for functions. (R7) `#logic_tier` and the tier attributes had R4's defect in a second resolver. (R8) A type parameter mentioned only in the body gave broken generated code; it is now rejected with a message, because calls of lifted functions infer type arguments from the signature (passing them explicitly is a step 3i item). (R9) A marked `mutual` block of independent definitions lifted only its first dependency group. (R10) A flattened auxiliary that doesn't mention a group type parameter couldn't infer it; calls of generated units now pass type parameters by name. (R11) Members of a marked `mutual` block that call each other without a cycle are now lifted callees first. Each test failed before its fix. **Lesson:** the Y-tests covered the brief's shapes but not their combinations (nesting depth, binder visibility, returned functions). Step 3i should add generated combinations of these, not just hand-picked cases.

## 3. Answers

**Q16.** At the earliest representation the lifter reads, Lean does not beta-reduce or inline anything in Y1.1–Y1.12. That representation is the skeleton's structural pre-definition or value, and its matchers. `let` is kept as a non-dependent `let`, printed `have`. Redexes stay redexes, also inside `match` alternatives and in pre-definitions of recursive functions. `Tests/Q16.lean` pins the sources with `#guard_msgs`. Matcher elaboration introduces only alternatives applied to their fields, and `fun _ => rhs` applied to `()`. Both have variable or constructor arguments. So no case is affected, and nothing needed preventing.

**Q13 (complete).**

- Skeletons live at `LogicSkel.<public name>`, recorded in `skeletonExt`.
- While a body is elaborated, every other visible logic definition has an axiom stub at its public name, with its skeleton's type. Lean's own name resolution then applies unchanged, and every message names user declarations.
- References are renamed after the environment is restored.
- This works for every case in Y3: recursion, mutual groups, root and alias clashes, a same-namespace plain declaration, two namespace levels, locals, `open`, qualified names, imports and partial application.
- The restriction "a logic definition may not reuse a name that resolves to a plain declaration" is dropped. Only an existing constant at the exact public name is rejected, since Lean couldn't declare it.

**Cost of stubs.** Measured with `scripts/stub-cost.sh` on the cloud container: one definition with `N` visible logic definitions, median of 5.

| Visible definitions | All stubbed (default) | Only mentioned names (`cleap.stubOnlyMentioned`) | Whole module, all stubbed |
| --- | --- | --- | --- |
| 10 | 5.8 ms | 4.6 ms | 1.5 s |
| 100 | 23.5 ms | 4.5 ms | 2.8 s |
| 1,000 | 171 ms | 14.2 ms | 88.7 s |

The cost is about 0.17 ms per stub, so a module of `N` logic definitions costs O(N²). That **needs a remedy** before the library declares many logic definitions. Stubbing only the definitions whose last name component occurs in the command is implemented and cuts the cost about twelvefold at 1,000. It isn't the default yet, because it is incomplete: a name produced by a macro or notation that expands to a logic definition's name isn't in the source syntax. A complete remedy would stub lazily from the name resolver, which Lean doesn't expose as a hook. A middle course would stub the mentioned names plus every logic definition registered with a notation.

## 4. Choices made

| Choice | Why |
| --- | --- |
| `@[logic] def` elaborates at the public name with stubs, then restores and declares the skeleton with `addPreDefinitions` | Messages show user names, termination errors included; recursion resolves as in Lean; the skeleton is still compiled by Lean (D5) |
| A logic definition is lifted when it is declared, so its body can only use logic definitions declared before it | Same rule as Lean's; no separate lifting step |
| `logic_narrowing` and `logic_rigid` are ordinary attributes, not interceptors | They apply to existing declarations, where an ordinary attribute is right (unlike `logic`, D6); they also work as `@[logic_narrowing] def` on plain library code |
| Tiers are keyed by skeleton or existing name; `#logic_tier` shows the public name | Calls are renamed to skeletons before lifting |
| The class `Cleap.Lifted α β` (`β` an out-param) is the target of `deriving Lifted`, exported at the root | `deriving` resolves the class name in the current scope; without the export, users would write `deriving Cleap.Lifted` |
| `embed` takes one function per parameter, `(α → α') → T α → T.L α'`, plus a `Lifted` instance | Same signature as step 3x; the instance gives `Cleap.Lifted.embed` at every type |
| Nested occurrences get embedding units `T.L.embed_nK` in one mutual group | Structural recursion over nested types needs the container's functions in the group |
| Function values: one supply per arrow; definitions: one per group | Finding 3 |
| Choice between functions: a `NonDet` instance on `Supply → α → β` | Finding 4 |
| `free` at a function type rejected | No meaning for observation by application |
| Lets are emitted with their lifted type (`let x : T' := …`) | `NonDet.fail` and other class constants otherwise leave instance problems stuck (Y1.6) |
| A sibling call is suspended once per occurrence, as `Unit → R` | Finding 5 |
| Eta-expansion of point-free bodies only when the arguments are values | Finding 6 |
| Placeholders, the `logic` attribute syntax and `#audit_generated` keep the experiments' names | The brief; recorded in finding 10 |
| The option is `cleap.showGenerated` (not `logic.showGenerated`) | Option names are global, and `Experiments` registers the other |
| `CleapCompat` has two roots, `With` and `Without`, and `scripts/check-compat.sh` checks they're identical below the first line | They declare the same names, so no module can import both |
| `Cleap.Prelude` is added to the `lake test` audit's default roots and axiom-free modules | It is runtime code that generated code calls; the metaprograms aren't audited there (they use `partial def`) |
| Test enumerator in `Tests/Basic.lean`: per-type `Collapse` instances, fuel 32 | The brief: structural, fuel-bounded, not generated |

## 5. Recommendations for step 3i

**What the generator must emit to connect to the runtime.**

- `KicsLean.Search.Program α = Nat → Supply → α`, which is exactly the shape of a generated nullary `f.L` that takes a supply. A deterministic one (`supply = false`) needs `fun n _ => f.L n`.
- Per lifted type, instances of `KicsLean.Normalize`, `KicsLean.ApproxOrder`, `KicsLean.Unify` (`=:=`), `KicsLean.Semantics` and `KicsLean.Agrees`, and of `KicsLean.Completes` and `KicsLean.LawfulProbe` where the theorems need them. Their hand-written instances for `N.L`, `Bool.L`, `List.L` and `Pair.L` are the templates.
- Per function, the fuel-monotonicity lemma (D22) and the refinement proof that `Refining` needs for the iterative search.

**What is needed from `KicsLean` beyond `Core`:** `Search` (`Normalize`, `Program`, `Refining`, `search`), `Order`, `Lifted` (`Unify`), `Meaning`, `Agreement`, `Completeness` and `Proofs`.

**How the generated `narrow` agrees with `KicsLean`'s.** They have the same shape:

- one `NonDet.choice i ars` with one arity per constructor, in constructor order;
- branch `k` is `k (Cₖ (hole (ID.child 0 i)) …)`, and an index past the arities is `fail`;
- `ID.child t i` is `KicsLean.ID.arg t i`, so argument holes are `ID.arg` exactly as in `KicsLean.N.L.narrow` and `List.L.narrow` (checked in `Tests/RegressTypes.lean`).

There are two differences:

- The generated code builds fields with the class method `NonDet.hole`, where the hand-written code uses the constructor `.hole` for same-type fields. These are definitionally equal: the instance is `⟨.choice, .fail, .hole, .guard, .cut⟩`.
- `KicsLean` names pairs `Pair.L` with constructor `mk`, while the generator lifts Lean's `Prod` to `Prod.L` (same constructor, same arity `[2]`).

Step 3i should either generate `Prod.L` and retire `Pair.L`, or map `Prod` to `Pair.L`. The generated `N.L` in the tests is a separate type from `KicsLean.N.L`, by design: generated types live in the user's namespace.

**Other recommendations.**

- Settle the stub cost before the core library is declared tier 1 (section 3).
- Add the attribute allow-list (finding 9).
- Lift `where` and `let rec` auxiliaries (finding 8).

## 6. Traceability

| Requirement or decision | Where exercised |
| --- | --- |
| L1 (conservative): no reserved word, other declarations unchanged, `<\|>` unchanged outside | `Tests/Surface.lean` (S1, S2, fall-through), `CleapCompat/` (S3) |
| L3, L9 (structural, kernel-checked, no axioms) | `Meta/Audit.lean`, `Tests/Audit.lean` (285 declarations), `Tests/AuditSelfTest.lean`, `lake test` on `Cleap.Prelude` |
| L4, L5, D27 (sharing, call-time choice) | `Tests/Sharing.lean` (Y1.1–Y1.12), `Tests/Q16.lean`, `Tests/Shapes.lean` (`tw`, `tw2`) |
| L8, D8, D20 (existing definitions, tiers) | `Tests/RegressCore.lean`, `Tests/Surface.lean` (tiers) |
| D2 (lifted types, n-ary node, `narrow`) | `Meta/Types.lean`, `Tests/RegressTypes.lean` |
| D3 (fuel, matchers, flattening, suspended siblings) | `Meta/Plan.lean`, `Meta/Lift.lean`, `Tests/Shapes.lean` |
| D6 (skeletons, stubs, no public plain declaration) | `Meta/Surface.lean`, `Meta/Names.lean`, `Tests/Names.lean`, `Tests/Surface.lean` |
| D7 (scoped choice) | `Meta/Surface.lean` (`Logic.Surface`), `Tests/Surface.lean` (S2) |
| D11 (supply sites) | `Meta/Lift.lean`, `Tests/RegressFuns.lean` (`coin`, `twoCoins`) |
| Q13, Q16 | Section 3 |

`doc/TRACE.md` section 9 has the same mapping in the trace format, and `doc/CHECKS.md` documents C1, C5 and the new C6.

## Proposed changes to DESIGN.md

- *Lifting preserves sharing*:
  - "only when their argument is a variable or a constructor" (finding 1);
  - "a `match` on an expression binds it once" (finding 2);
  - "a function value takes one supply per arrow; a definition one per group of lambdas" (finding 3);
  - a choice between functions is a pointwise `NonDet` instance (finding 4).
- *Strictness and termination* and D3: "one suspension per occurrence of a sibling call" (finding 5).
- *Elaboration*, *Names*, D6 and Q13:
  - the stub mechanism is confirmed for recursion and mutual groups, and Q13 is settled;
  - drop "Until then, a logic definition may not reuse a name that resolves to a plain declaration";
  - add the stub cost and the remedy as an open item.
- *Surface*:
  - `deriving Lifted` targets the class `Lifted α β` with `embed`;
  - the attribute allow-list (finding 9);
  - the shapes rejected for now (finding 8).
- Q16: settled (section 3).
