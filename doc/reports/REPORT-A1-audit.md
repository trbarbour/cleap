# Report: step A1 (audit and constructivity)

15 December 2026 · brief: `doc/TASK-A1.md` · code: `Cleap/Meta/Audit.lean`, `Audit/`, `AuditFixtures/`, `scripts/`, `KicsLean/` (proofs only)

All four parts are done, in the brief's order. The headline result goes further than the brief asked: **the exception list is empty**. Every theorem of the verified runtime, of the generator's tests and of the generated proofs now uses at most `propext` and `Quot.sound`, which is L13's target for proofs.

| Count | Before | After |
| --- | --- | --- |
| `KicsLean` theorems that need `Classical.choice` | 103 of 1,140 | 0 of 1,147 |
| Theorems and recorded declarations in R9's scope that need it (`KicsLean`, `Bench`, `Cleap`, `CleapTests`) | 121 of 3,015 | 0 of 3,022 |
| Roots on the exception list | 16 | 0 |
| Generated proofs (of 289) at profile `propext + Quot.sound + Classical.choice` | 10 | 0 |

The 1,140 and 103 match Fable's measurement on `fce7d5f`. The seven new `KicsLean` theorems are the local replacements for classical core lemmas (section 1.3). The starting list (121 declarations, 16 roots, with reasons and next steps) is commit `f8d9d71` of `Audit/ExceptionData.lean`.

## 1. Status

| Criterion | Status | Evidence |
| --- | --- | --- |
| `lake build --wfail` succeeds; all checks pass, with the audit's three parts in place of the old walk | Met | CI on the PR; locally `lake build --wfail`, `lake test`, `check-forbidden`, `check-classical`, `check-compat`, `test-checks` |
| F1–F5 behave as specified; F3 fails before and after the unrelated registration | Met | F1–F4 in `Cleap/Tests/AuditSelfTest.lean`, F5 in `AuditFixtures/Classical.lean` (golden file `AuditFixtures/expected-audit.txt`) |
| The exception list exists, CI enforces it, and it is smaller at the end | Met: 121 → 0 | `Audit/ExceptionData.lean`, rule R9 of `lake exe audit` (C3); the self-test list exercises a missing entry, an unknown name and a stale entry |
| The four named roots no longer use `Classical.choice` | Met, and the twelve other roots too | Section 1.3 |
| No theorem statement changed | Met | Only proofs changed; two `Decidable` instances and seven lemmas were added |
| `doc/CHECKS.md` describes the three checks, the profiles and the list; `doc/TRACE.md` section 14 names L13 and L20 | Met | |
| This report | Met | |

### 1.1 A1.1: three checks

`Cleap/Meta/Audit.lean` now runs three checks on every recorded declaration (G1 is unchanged):

1. **Structural.** No generated declaration reachable from it uses `WellFounded.fix`, `WellFounded.fixF` or `Lean.Order.fix`. There is no boundary. The walk follows generated code only: recorded declarations, Lean's auxiliaries of them (named below them), and the Cleap library outside its tests (section 2.2).
2. **Computation.** A generated definition depends on no axiom at all, up to the callees of its tier 2 calls. Each axiom found is classified. It is *computational* when the compiled code needs it: a walk that skips proofs, types and type formers (`isProof`, `isType`) still reaches it. Otherwise it is *logical*. A bundle may not have a computational axiom; its logical axioms are judged by check 3. The boundary is read off the term being walked. The walk skips `f` only where `f` is the function argument of `KicsLean.rigid1/2/3`, `rigidDec` or `rigidDec2`, or the value argument of `KicsLean.embed`, in that term, and is also registered.
3. **Dependencies.** A walk over every constant, with no boundary. It reports each axiom with a dependency path and computes the profile. A generated definition may have `propext + Quot.sound` at most. A generated proof may have the three permitted axioms at most; R9 decides `Classical.choice`.

The fixtures behave as specified:

| Fixture | Result |
| --- | --- |
| F1 `good` | Passes the three checks; `#audit_report`: profile `none` |
| F2 `f2 := gcdW four six` | Passes. The report gives `propext` through `gcdW → Nat.gcd → Nat.gcd._unary → … → propext`, and lists `gcdW` as a rigid callee. `f2'` calls a user's own well-founded `halve` rigidly and passes check 1 too |
| F3 `f3 := badW four`, with `badW → helper → fixtureAx` | Check 3 fails with the path `f3.L → badW → helper → fixtureAx`. `badW_spec`, a theorem about the wrapper, fails with the same path. After `f3' := badW six` registers the same wrapper again, the verdict on `f3.L` is unchanged |
| F4 `compUse` and `proofUse` | `compUse` fails as `uses Classical.choice computationally (not executable): compUse → pick → Classical.propDecidable → Classical.choice`. `proofUse` is classified `in a proof or type (logical)` |
| F5 `usesEm`, `viaHelper` | R9 fails both, naming the root `AuditFixtures.Classical.usesEm` (via `Classical.em`), with the path |

`#audit_generated` now pins the counts per profile. Generated definitions: 508 at `none`, and 1 at `propext + Quot.sound`, through `Nat.gcd`. Generated proofs: 201 at `none` and 88 at `propext + Quot.sound`. Before A1.3, ten generated proofs needed `Classical.choice`: the `instAgrees` and `instCompletes` bundles of the connected types.

### 1.2 A1.2: pinned profile and exception list

Rule R9 of `lake exe audit` covers every theorem and every recorded generated declaration under `KicsLean`, `Bench`, `Cleap` and `CleapTests`. It skips the self-test's fixtures and the metaprograms in `Cleap.Meta`. For each declaration that needs `Classical.choice`, it computes the *roots*: declarations of the package, reached through the package, that directly use a core constant needing choice. Each root must list the declaration. Unknown names are violations, and an entry that is no longer needed gives a warning. The exception list is a typed Lean value (`Audit/Exceptions.lean`, `Audit/ExceptionData.lean`). `--emit-exceptions` regenerates it from the inventory, keeping the existing reasons, and `--report` prints the inventory by root.

The headline profiles are pinned in `Cleap/Tests/Audit.lean` with `#axiom_profile`:
- `theoremE`, `Refining.search_complete`, `mergeSpec`, and step 3i's `answers_iff`, `search_exact`, `search_has_instance` and `toRef_add`: `propext + Quot.sound`;
- the T2 theorems `rigid1_embed`, `rigid1_mono`, `rigid1_good`, `rigid1_sound`, `rigid1_complete` and `rigid1_subset`: `none`.

The `#print axioms` pins in `Correspondence.lean` and `Milestone.lean` now show `[propext, Quot.sound]`.

### 1.3 A1.3: the roots removed

| Root | Cause | Fix |
| --- | --- | --- |
| `wellScoped_add_alias` | `open Classical`: the rank of the extended map split on the proposition `Dep D x z` | The rank splits on the occurs check `D.occurs x z` instead. No soundness proof was needed: the rank argument only needs a test that holds at `x`, fails at `y`, and is closed under the map's edges. The occurs check is closed under alias edges because it depends only on the canonical ID (`occursF_succ_canon`). It is closed under argument edges because it is antitone in fuel (`occursF_antitone`): running out counts as "occurs". It holds at `x` by `occursF_of_dep`, and fails at `y` by hypothesis |
| `aliasSpec`, `step_spec` | `by_cases` on `MergeCase`, with no `Decidable` instance | `decidableMergeCase`, `decidableIsCtor` |
| `aliasSpec` (second use) | In the fuel-0 case, `omega` proved a non-arithmetic goal with `Classical.byContradiction` | `exfalso` before `omega` |
| `bfs_eq` | `by_cases` on `probe D t = .cut`; `Probe` has no `DecidableEq` | `Probe.decidableEqCut`, by cases |
| `nodup_length_le` | Core `List.length_erase_of_mem` and `List.mem_erase_of_ne` | Local proofs by induction |
| `rounds_sorted` | Core `List.pairwise_lt_range` | `pairwise_lt_range_constr` |
| `searchRounds_after` | Core `List.filter_eq_nil_iff` | `filter_eq_nil_of` |
| `addAliasF_same`, `addBind_same_holds` | `simp` closing `l.length + 1 = l.length` with core `Nat.add_eq_left` | `simp only [List.length_cons]`, then `omega` on `False` |
| `N.L.narrow_sound`, `Bool.L.narrow_sound`, `Refining.search_complete` | `simp` with core `Nat.add_eq_zero`, `Nat.right_eq_add` | Direct arguments |
| `sameAs_refl`, `model_spec`, `N.L.simulate`, `Bool.L.simulate` | `simp` rewrote `n == n` with core `beq_self_eq_true`, whose `LawfulBEq Nat` goes through `Nat.instLawfulEqOrd` and `Nat.instTransOrd`, proved classically | `nat_beq_self` (`@[simp high]`, proved by `decide_eq_true rfl`) in `KicsLean/Meaning.lean` |

### 1.4 A1.4: the development rule

`scripts/check-classical.sh` (CI check C7) rejects `open Classical`, the `classical` tactic, `Classical.byCases`, `Classical.em` and `Classical.choice` in the code of the migrated modules. Comments are removed first. The migrated modules are listed by name: every `KicsLean` module (all are now free of choice), plus `Cleap/Prelude.lean` and `Cleap/PreludeProofs.lean`. The negative fixtures `AuditFixtures/ClassicalText.lean` and `ClassicalComments.lean` are not imported anywhere, and `test-checks.sh` checks that all five forms are caught and comments are ignored.

## 2. Design findings

### 2.1 L13's proof target is reachable for the runtime, cheaply

The brief asked whether `propext + Quot.sound` is reachable for the runtime at reasonable cost. It is reached. All sixteen roots were removed in one session, with 169 lines added and 31 removed in six `KicsLean` modules, and no statement changed. Only four roots were deliberate uses of classical logic, and each had a short decidable replacement. The other twelve were incidental: `simp`, `omega` and `by_cases` pulled in core lemmas that Lean 4.25 proves classically.

That points to the real risk. Classical dependencies come back through tactics, not through anything a reader can see:
- `simp` lemmas about `Nat` arithmetic (`Nat.add_eq_zero`, `Nat.add_eq_left`, `Nat.right_eq_add`);
- `beq_self_eq_true` at `Nat`;
- `List` lemmas (`filter_eq_nil_iff`, `pairwise_lt_range`, the `erase` lemmas);
- `omega` on a goal that isn't arithmetic;
- `by_cases` on a proposition with no `Decidable` instance.

None of these names a classical principle, so **V6's text check would catch none of them**. The resolved check is what holds the line: R9, the pinned profiles and check 3. This confirms V6's own caveat, and argues for keeping the profile pins on every headline theorem. Which core lemmas are classical also changes between Lean versions, so a toolchain upgrade may add roots. The pins and R9 will show exactly where.

### 2.2 V1's "rule G2 as now" doesn't work once V2 removes the rigid stop

The old G2 walked every declaration of the package and relied on the rigid stop to keep user code out. Without the stop, a user's own function by well-founded recursion, called rigidly from generated code in the same package, failed check 1. A test case showed it: `halve` called through `halveW`. ADOPTION A1's F2 says the opposite should happen ("its recursion form alone does not fail the generated wrapper"). F2 itself passed only because `Nat.gcd` lives in core, which the walk never entered.

Check 1 now follows generated code only: recorded declarations, Lean's auxiliaries named below them, and the Cleap library. This is a *scope*, not a stop. It comes from the generator's record of its own output, so no registration of a call can change it, and V2 still holds. **Proposed change to D29 (1):** "Generated definitions, and the generated code they reach, are structural."

### 2.3 Check 2: "no axioms" or "no computational axioms"?

D29 (2) says "generated computation uses no axioms", and V1 says "generated definitions use no axioms". F4 asks for proof-only uses to be *classified* as logical. I kept the stricter rule for generated definitions, following ADOPTION's "keep stricter existing rules": no axiom in any position, up to the tier 2 boundary. Each violation is labelled computational (not executable) or logical. For bundles, which pack theorems, only the executable requirement applies. **Proposed wording for D29 (2):** "Generated definitions use no axioms in any position, up to their tier 2 callees; a bundle's compiled part uses none. Each axiom found is classified as computational or logical."

### 2.4 V2: the boundary from the term

The brief asks for a walk that stops "only at a callee recorded for the declaration being audited". Recording callees per declaration would have meant changing `Cleap/Meta/Lift.lean`, which is outside A1's files. It also isn't needed. A generated declaration's own term shows which functions it calls rigidly: the function argument of a tier 2 combinator. Check 2 reads the boundary off each term walked, and also requires the callee to be registered, so it is never more permissive than the old rule. Because each constant's result depends only on its own term, one memo serves every declaration, and registration order can't matter. `rigidCalleeExt` is still global, but now it can only *narrow* the boundary.

### 2.5 Smaller findings

- **The root of a dependency is the useful unit.** One root carries many dependants: `aliasSpec` alone had 70 at the start. So the list is grouped by root, and R9 requires each declaration to be listed under each of its roots. A new root therefore fails CI even for a declaration that is already listed under another root.
- **Metaprograms.** The structures in `Cleap.Meta`, such as `LiftState`, get automatic theorems (`mk.injEq`, `sizeOf_spec`) that need choice through Lean's own data structures. They aren't verified claims, so R9 excludes `Cleap.Meta`.
- **`lake test` needs the oleans of `lake build`.** R9 reads the `CleapTests` environment. CI builds first, so this holds there.
- **`Experiments/`** still uses step 3x's single walk (`Experiments/Meta/Audit.lean`), outside A1's files. It audits experiments only.

## 3. Remaining exceptions

None. The list is empty, and R9 now fails CI on any new use of `Classical.choice` in its scope. Outside the list, and outside A1's scope:

| Where | What | Estimate |
| --- | --- | --- |
| Lean core under rigid callees | `Nat.gcd` brings `propext` (reported by check 3, F2). Core's classical lemmas are reported, not changed | Nothing to do in this project |
| `Cleap.Meta` structures | Automatic theorems need choice through `Lean.NameMap`, `Lean.LocalContext` and similar | Not verified claims; excluded on purpose |
| Self-test fixtures | `okThm`, `ax`, `pick`, `fixtureAx` | Deliberate |

ADOPTION A1 says to close A1 for the verified core when the list is empty and transitive checks permit at most `propext` and `Quot.sound`. Both now hold for `KicsLean`, `Cleap.Prelude` and every generated proof in the tests.

## 4. Choices this brief didn't fix

1. **The exception list is a Lean value**, grouped by root. Its names are checked when the audit runs, not when it compiles: the executable doesn't import the libraries it audits. Reversible: the same data could become a Markdown table.
2. **R9 lives in `lake exe audit`; checks 1–3 run at build time** (`#audit_generated`). The list is enforced only by the executable. At build time, a generated proof's ceiling is the three permitted axioms, and the pinned counts per profile catch any change.
3. **R9's scope** is every non-internal theorem plus every recorded generated declaration. Internal auxiliaries (`_proof_1`) are covered through the declarations that use them. A root that is an auxiliary is reported as its owner.
4. **Check 1's scope** is generated code (section 2.2). **Check 2's boundary** is read from the term (section 2.4).
5. **The migrated modules** are all of `KicsLean` plus the Cleap prelude, listed by name. New modules from R1 or S1 join only when someone marks them, so their PRs aren't blocked.
6. **Comments are ignored by the V6 text check**, unlike C1, so a comment may name the classical lemma a proof avoids.
7. **`lakefile.toml`** gained the library `AuditData`. Lake builds a module only if it belongs to a library. This is a one-stanza change outside A1's listed files.
8. **Pinned `#print axioms`** in `Cleap/Tests/Correspondence.lean` and `Milestone.lean` were updated (`Classical.choice` removed), with their comments. These files are outside the list, but their pins had to follow the proofs.

## 5. Recommendations for step E1 (capability report)

- **Consume `Profile` and the rigid-callee list per query, not per declaration.** `#audit_report` already computes, for any declaration, its profile, a path to each axiom, and the functions where check 2 stopped. That is L20's "reports its transitive axioms and the plain functions it calls rigidly". E1 can call the same functions (`axiomReport`, `compAxioms`, `classicalRoots`) on a query's `R` bundle and its search theorem.
- **Report the computational/logical split.** A user running a query cares whether the *compiled* search depends on an axiom: it must not. Whether the *evidence* does is a separate question. Check 2's classification gives both.
- **Pin the capability report next to the profile pins**, so that a toolchain upgrade that reintroduces a classical core lemma shows up as a capability change, not only as an R9 failure.
- **Rigid callees with axioms deserve a line of their own** ("`gcd` assumes `propext`"). A tier 2 callee is user code whose assurance level the user should see, as ADOPTION A1's last sentence asks.
- **D31's closed specialisation:** once rigid calls are emitted as checked closed specialisations, check 2 could read the callee from the specialisation's own name, not from a combinator argument. `rigidCombinators` is the one place to change.
