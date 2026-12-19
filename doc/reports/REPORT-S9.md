# Report: step S9 (the transition at a post: opening a pair without losing the discovery proof)

19 December 2026 · brief: `doc/TASK-S9.md` · design: `doc/DESIGN.md` D36, D41, L17, L19, Q27 · code: `KicsLean/Prepare.lean` (new: the operation and its laws), `KicsLean/BranchSearch.lean` (the switch), `KicsLean/Derive.lean` (the universe, the invariant, legality), `KicsLean/PairField.lean` (the walk on paths of single-constructor parents), `KicsLean/Legal.lean` (documentation), `Cleap/Bridge/PairRouteClient.lean` (one closure pin) · tests: `KicsLean/S9Matrix.lean` (new) · trace: `doc/TRACE.md` §81

**Status: complete, S9.0 to S9.4.** Every theorem of the brief (Z1 to Z8) is proved and every test (I1 to I6) is pinned. `Certified`, `ModelCert` and every statement of `Cleap/Bridge/Statement.lean` are unchanged (the file has no diff); no class of `KicsLean/Branch.lean` changed.

- Every new theorem depends on at most `propext` and `Quot.sound`; the axioms are pinned. `KicsLean/Prepare.lean` and `KicsLean/S9Matrix.lean` are on the migration list and imported by the root module. All checks of `doc/CHECKS.md` pass: C1 (349 files clean), C2 (`lake build --wfail`, 481 jobs), C3 (R9: 12465 declarations, 0 need `Classical.choice`; 11292 declarations, no violations), C4 (`scripts/test-checks.sh`), C6, C7 (187 modules), CS1, CO1.
- Two pins moved, both listed under I5 below. No `#logic_record`, K7 round or REPORT-C3b benchmark changed.
- Fable was not consulted: nothing was a difficulty, and the findings below are proposals for the next design round, not blockers.

> **The gap was exactly where Astra put it, and one field closes it.** The only proof that used "a post leaves the map unchanged" was the post case of the derivation's step (`dstep`), through the invariant's roots. Extending the universe with the roots of the posted atoms' references (`univRoots`) and reading the post's child through `preparePost` was enough; `canon_root` keeps the representatives inside, with no new lemma about them. The rest of the tree (S1 to S4, A1, A2, pruning, delivery, the run theorems, the claims) needed no change in statement, and almost none in proof.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| Z1, I1 (S9.0) | Done, pinned | `S9.roots_nil`, `S9.not_rootsIn`, `S9.old_bound_fails` (the old bound is 1 for every valuation; the opened branch has size 2), `S9.i1_old` (today's `refsOK` refuses `p.0` on the empty map, and `reachB` fails, so the reason the search reported before the switch was a dead field) |
| Z2 (S9.1): the laws of X3 | Done | `preparePost_spec` (valid with the atom posted, `refsOK` in the result, extension at the front, valuations both ways, roots), `preparePost_idem`, `preparePost_of_refsOK`, `preparePost_refused`; per reference `prepareID_spec`, `prepareRefs_spec` (`KicsLean/Prepare.lean`); on the cases `S9.z2_cases` |
| Z3 (S9.2): the invariant with the enlarged universe, the size bound | Done | `univRoots`, `DInv.roots`, `dstep` (post case), `size_le`, `derive_aux` (`KicsLean/Derive.lean`) |
| Z4 (S9.3): soundness of the switched search, witnessed labels, `searchIStages_cert`, `Certified.of_good_typed` | Done, statements unchanged | `bchildren`, `refusedP`, `refusalOf` read `preparePost`; `bchildren_valid` and `covers_step` use `preparePost_spec`; `searchB_root_iff` uses `preparePost_of_refsOK`; every downstream theorem rebuilt unchanged |
| Z5 (S9.3): the derivation from success and the run theorems, legality through `preparePost` | Done | `RefsLegal` now says the post is prepared (`(preparePost S b.map a).isRefused = false`); `RefsLegal.of_refsOK`, `RootRefs.legal`, `LegalS.refsLegal`, `derivation_of_semA_legal`, `run_witnessed_path` (unchanged statement) |
| I5 | Done, two pins | See below |
| Z6 (S9.4) | Done | `S9.z6_derivation` (every coherent, well-typed σ with `p.0 ≥ 1`), `S9.z6_run` (from one stage on every round of the reference schedule witnesses a derivation's leaf whose value observes zero), `S9.z6_witness` (the run's candidate is witnessed by `[1]`; a valuation that holds for its branch and meets `ModelCert` for `[1]` reads `p` as `app 0 [p.0, p.1]` with `p.0 ≥ 1`) |
| Z7 | Done | `S9.z7_nested` (`q.1.0`: `q` and `q.1` opened in one post), `S9.z7_alias` (`p ~ r`: the opening goes to `r`), `S9.z7_alias'` (`r ~ p`: `p` opened); derivations `S9.z7_derivation` |
| Z8 | Done | `S9.z8_one` (one atom on `p.0` and `p.1`: one opening), `S9.z8_two` and `S9.z8_second` (two atoms: the second post finds `p` decided and opens nothing); derivations `S9.z8_derivation` |
| I2 | Done, pinned | `S9.i2`: one witnessed answer, map `[(p, ctor 0 2)]`, log `[(g, p.0 ≥ 1)]` (the raw atom), two nodes, exhaustive |
| I3 | Done, pinned | `S9.i3`: no answer, no refusal, exhaustive (the leaf is refuted by the interval closer) |
| I4 | Done, pinned | `S9.i4`: `x.0` for the number root `x` is refused as a dead field; `p` as an operand as a wrong type |
| I6 | Done, pinned | `S9.i6`: see X4 below |
| TRACE §81, this report | Done | |

**I5.** Two pins moved; no record, K7 round or benchmark did.

1. `Cleap/Bridge/PairRouteClient.lean`: the closure of the generator holds 134 modules, not 133; the new one is `KicsLean.Prepare`. Expected: the search imports it.
2. `LegalS.refsLegal` depended on no axiom; it now depends on `propext` and `Quot.sound`, through `preparePost_of_refsOK` (an admitted atom is prepared with no opening). Every theorem that uses it already had both.

## 2. Design findings (against D36, D41, Q27 and X1–X9)

**F1 (X5): the universe needed only the references' roots, and representatives needed nothing beyond `canon_root`.** An opening adds `(D.canon p, ctor 0 a)` where `p` is a strict ancestor of a reference `x`, so `p.root = x.root`; `canon_root` gives `(D.canon p).root ∈ R` from `RootsIn R D`. So `univRoots σ t = roots t ++ (posts σ t).flatMap (refs ↦ roots)` is enough, fixed before the induction. `GrowsIn` was not needed: `preparePost_spec` states the extension (`∃ l, D' = l ++ D`) and the roots directly. The roots of atoms that the σ-path does not post are not in the universe, and need not be: an opening happens only at a post, and `posts_mem` says the post is on the σ-path.

**F2: only one proof used that a post leaves the map unchanged beyond the invariant.** `dstep`'s post case rebuilt `DInv` with `hI.roots` for the child's map. Nothing else did: validity of the child (`bchildren_valid`), coverage (`covers_step`), soundness, the pruned and delivered searches, `LocalDiscovery`, `AltBound` and the run theorems are stated over `bchildren` and go through it. `covers_step` needed the converse law (a valuation that held still holds), which `open_one` gives. `searchB_root_iff` (A2) uses `preparePost_of_refsOK` because its atom is admitted on the empty map.

**F3 (X4): the walk's cost is charged to nothing in the search.** A post is one node, as before; it has at most one child, so the branching bound is unchanged (`S9.t_branching` gives 1 for the brief's term). The cost is measured beside the search: `prepareCost a`, one step per ID on each reference's path (2 for `p.0`, 3 for `q.1.0`, 4 for `p.0 + p.1`), and `Prep.openings`, the growth of the map (1, 2, 1). Proposal: if a bound on work per node is ever wanted, charge `prepareCost` to the node's credit; it is bounded by the atom's size times the depth of the type, so no budget is needed for termination.

**F4 (X1): "none recomputes it" is met as one definition, three uses.** `bchildren`, `refusedP` and `refusalOf` each apply `preparePost` to the same map and atom; it is one pure function, so the child, the refusal and its reason agree by definition (`refusalOf_isSome`), and no other check of a post remains (`refsOK` survives as the agreement lemma's side and in the legality walk).

**F5 (X2): a shared ancestor and an alias need no special case.** The walk re-reads `decision` (through `canon`) after each opening, so a second reference below the same pair, or below a pair aliased to it, finds a constructor and passes (`S9.z8_two`, `S9.z8_second`). On a compatible, well-scoped map, a parent with a single-constructor type code is undecided or decided with its one constructor (`decision_sole`), and a representative is never an alias (`lookup_canon_ne_alias`), so the walk never refuses a `SolePath` reference (`prepareID_ok_of_solePath`).

**F6 (Q4): the refusal theorems are restated through the walk.** `refusalOf_deadField_iff` now reads "the walk of the references is refused", `refusalOf_wrongType_iff` "the walk succeeds and a reference is not a number". The old statements (an unreachable reference; all reachable and one not a number) were statements about `refsOK`, which the search no longer uses. Proposal: record in D36 that a dead field is a field no constructor justifies and no opening can supply. `refusalOf_clash_iff` lost `Quot.sound` (now `propext` only).

**F7 (X9): the legality walk for generated code does not accept a projection, and isn't short to extend.** `Legal`'s atom rule asks `AtomRefs S Γ a`: each reference in the scope `Γ`, which only a choice or a binding extends. A projection of an unopened pair is in no scope. Accepting it needs a second atom rule, `SolePath S x ∧ typeCodeOf S x = some .nat` (decidable, so the walker can discharge it by `decide`), and its proof `LegalProbe.probe` stated through `preparePost` rather than `refsOK` (which is false for it). That changes the class `LegalProbe`'s statement and the generated `T.L.unify_lg` lemmas, so it is not done here; the terms of S9.4 are built by hand, and their legality comes from `preparePost_ok_of_solePath` (`S9.derivation_of_guards`). Proposal for the next round: make `LegalProbe.probe` conclude `isRefused = false`, add the rule, and keep `AtomRefs` as the case where nothing is opened.

**F8: what a pair program adds to this transition.** Nothing in the operation or the universe: `univRoots` is generic over `DemandBound`, and `preparePost` doesn't look at the term. A pair program (P8) needs its own `DemandBound` instance (posts and roots of a pair term) and its probe's `bprobe_cases`; the opening it then gets is the same. What it adds is the value side: a pair hole in the value is read from the same valuation as the opened fields, which `joint_of_leaf` (S8) already gives. The joint test of P8 and S9 is the step after, as the brief says.

**F9 (X6): `N.L.roots` kept its meaning.** It still skips atoms (`S9.roots_nil`); the bound on map keys is `univRoots`, a separate definition.

**F10 (X8): agreement.** The alias-free and opened-path cases are special cases: an atom admitted today is prepared with the map unchanged (`preparePost_of_refsOK`), which is the only fact the old proofs needed. A field of an undecided number root is a dead field (`S9.i4`, `z2_cases`), and a pair as an operand a wrong type.

## 3. Proposals for `doc/DESIGN.md`

1. **D36:** a post is admitted by `preparePost`, which opens each undecided single-constructor parent on a reference's path, top-down, through representatives; the map of the post's child is the opened map. Its laws are X3 (`preparePost_spec`, `preparePost_idem`).
2. **Q27:** answered for scalar results: a number field of an unopened pair is posted (S9); the discovery proof holds over the universe `univRoots`.
3. **L19 / the derivation (S4 status):** the derivation's legality premise is stated through `preparePost`; the universe of map keys includes the roots of posted atoms' references.
4. **Legality (S5, X9):** F7's second atom rule and `LegalProbe` through `preparePost`, for generated code.
5. **D40 / cost:** F3, the walk's cost charged beside the node count, if wanted.
