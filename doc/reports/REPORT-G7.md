# Report: step G7 (mixed readers and graphs, generated against the hand targets)

20 December 2026 · brief: `doc/TASK-G7.md` · design: `doc/DESIGN.md` D41, D34 (not edited) · plan: Fable's ruling on the G7 plan (no escalation; its choices recorded in §2 F9 and §1) · code: `Cleap/Meta/PairEnvEmit.lean` (one operand representation, number result), `Cleap/Bridge/PairEnvAtomMixed.lean` (`postedTermsM_none`, `outerL`, `guard_atom_value_n`), `Cleap/Bridge/GraphPair.lean` (`numAt`), `Cleap/Bridge/GraphGenPair.lean` (the joint route) · harness: `Cleap/Bridge/TargetCompare.lean` (new, `#compare_target`) · targets: `Cleap/Bridge/G5Pair.lean`, `G6Mixed.lean`, `G6T2.lean` (generated, hand proofs kept as H1's references) · tests: `Cleap/Bridge/G7Tests.lean` (new), `Cleap/Bridge/G7Regressions.lean` (new), `Cleap/Bridge/G7Client.lean` (new, criterion 2) · trace: `doc/trace/G7.md` (TRACE G7; it replaces the section reserved in `doc/TRACE.md`, §134)

**Status: G7.1, G7.2, G7.3 and G7.5 done; G7.4 stopped by Fable's ruling (F).** The lifter extension for `(p.1, y)` works, but two evidence generators (`good`, `legal`) and the source extraction (`source%`) would need changes, which the ruling says to stop at: `pqProj` stays refused by name, with its old message (§2 F5). Axioms: every generated and hand theorem of the step at most `propext`, `Quot.sound` (compared by the harness, pinned). `AuditAll` and `E4Boundary` pin verdicts only (integration rule I1; merged `main` for that rule's textual conflict and A2).

## 1. Decisions, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| H1 | Done. `#compare_target gen hand` checks: the statement (`isDefEq` at default transparency, reported if only `.all` succeeds); the library frontier (the theorems reached through the module's own declarations, the query's `@[logic]` declarations counted as leaves) equal, or the difference printed and pinned (`frontier_may_differ`); no hand declaration in the generated closure; axioms equal and within `propext`, `Quot.sound`. Every route compared: both binder orders, a pair input with a number result and the converse. | `G5Pair`, `G6Mixed`, `G6T2` (16 comparisons, pinned) |
| H2 | Done. A recognised joint route that fails keeps its own error: `#logic_graph` without the joint readers' key says so (`G4Query.mixed`), an injected failure at the covers request's `"readers"` checkpoint is its own error (T6). No fallback. | `G4Query`, T6 |
| H3 | Done. Each atom operand is `(binder, Option path)`: a field of a pair binder or a scalar binder, for public and private binders alike, order and multiplicity kept, zero coefficients included (T5). The R3 pre-check runs the function the proof uses (`postedTermsM` when some operand is a scalar binder, else V14's `postedTerms`); `postedTermsM_none` is the subsumption lemma. | `PairEnvEmit.jointParts`; T5 |
| H4 | Done. The private route uses `graphSound_of_readers_priv`/`graphCovers_of_readers_ext` with `realises_priv` (`PubExt`: agree, earlier, dom, three premises). With only public earlier readers the generator uses I4's lemma, `PubExt.earlier_of_agree` (name kept, Fable). | `GraphGenPair.runCoversJoint`; I4 |
| H5 | Done. Disjoint footprints from the binders' laws, as per-binder decided facts `(by decide : ∀ r ∈ [ri], r ∉ [rest])`; the decoded tuple is in source order; nothing claims equal representations. | `coversAt_binders_dec` facts in the generated proofs |
| H6 | Stopped (G7.4, §2 F5). `pqProj` refused by name, message unchanged. | `G5Pair` pin |
| H7 | Done. One private scalar (a number or a pair, §2 F4). A second private unknown, a public binder after a private one, and fields of two pairs in one atom are refused by name. | `G7Tests` refusals `two`, `late`, `twoP` |
| I1 | Done. `pq.graphSound`, `pq.graphCovers` defeq to the hand theorems, frontiers equal (19, 30). | `G5Pair` |
| I2 | Done. `mx` (pair first, `G6Mixed`), `mxr` (number first, `G7Tests`), `nq` (number public, pair private), `pqN` (pair public, number result): statements defeq; `graphSound`/`graphCovers` frontiers equal. | `G6Mixed`, `G6T2`, `G7Tests` |
| I3 | Not done (G7.4 stopped). | — |
| I4 | Done. `i4_le`: `PubExt.earlier_of_agree` at G5's `pubN` reader. | `G7Regressions` |
| T1 | Done. `not_witnessFirst`, `t3_refused` moved verbatim (same namespace) from `G5Query` to the permanent suite. | `G7Regressions` |
| T2 | Done. Agreement and admissibility hold, `Env.Le` fails (a private number the earlier reader observed changes), so `PubExt` refuses: refused by monotonicity alone. | `G7Regressions.t2` |
| T3 | Done. An unfinished observation (fuel 0, `⊥`) refined to a numeral: `Env.Le` and admissibility hold, agreement fails (`x` changed), so `PubExt` refuses. | `G7Regressions.t3` |
| T4 | Done. `atom!(x + p.1 ≤ z) &> p` with `x z` and `z x` public: the permutation theorem (`selGraph_iff_fixed`, `Fixed.exch_iff`), a covered point, and the two graphs differ at a concrete input. | `t4_perm`, `t4_pos`, `t4_covered`, `t4_swapped_empty`, `t4_differ` |
| T5 | Done. `atom!(x + 0 * p.1 ≤ x + 4)`: the posted operands are the source operands in order, the zero coefficient kept; the cancellation mutant is refused by R3. | `t5`, `t5m` |
| T6 | Done. Injected kernel failure at `"readers"`: its own error, nothing left, `#e8_rollback` retry adds the two declarations. | `t6` |
| T7 | Statements unchanged. Three fixtures whose *refusal* was the test now see an accepted route: their pins changed (§2 F6). | `G4Query`, `G6OrderA/B`, `G6Tests` |
| Criterion 1 | Met: the hand proofs are kept as **H1's references only**, marked so in each module header. | headers of `G5Pair`, `G6Mixed`, `G6T2` |
| Criterion 2 | Met: `G7Client` imports only `Cleap.Bridge.GraphGenPair` and requests all five routes (`pq`, `mx`, `xm`, `nq`, `pqN`) through the public commands, short messages pinned. | `G7Client` |
| Criterion 3 | Met (harness checks, `#print axioms` pins). | — |
| E9 | No new emitting command: the joint route is a path of the three graph commands (their registration fixtures stand); the injected-failure test with retry is T6. `#compare_target` emits nothing. `G7Tests` is on test-checks' list of test-option setters. | `scripts/test-checks.sh` §10 |

## 2. Findings

**F1. One operand representation served every route.** `(binder, Option path)` covered one public pair with a private number, a pair and a number both public in either order, a number public with a private pair, and two public numbers with a pair (T4). Nothing route-specific was needed in the operand layer; the routes differ only in which reader theorem is applied (all-public or extension) and in the result reader (pair or number). The only cost: two proof paths for the guard, `GSA`/`GCA` (V14) when every operand is a pair field, `GSAm`/`GCAm` when one is a scalar binder, with `postedTermsM_none` showing the second subsumes the first. I kept both (Fable A) so V14's generated statements and pins are unchanged; folding V14 onto `GSAm` is a small follow-up if wanted.

**F2. Every generated statement was definitionally equal to its hand target at default transparency.** No statement differed, so the question "which was right" did not arise at the statement level. The dependencies differed in three ways, all pinned:
- *the user's statements* (`soundAt`, `coversAt`): the generator goes through `soundAt_binders`/`coversAt_binders_dec` (D2 over `Binders`), the G5 hand proof through the older `soundAt_env`/`coversAt_env` with `dec_agree`, `dom_of_total`. The generated path is the right one (D2 is G6's single representation); the hand proof predates it.
- *`coversAt` glue*: the generator destructures with `And.left`, `And.right`, `Exists.elim` where the hand proof pattern-matched. Harmless.
- *G6T2 (b)*: the hand proof of the number result's reader inlined an argument; the generator needed a library lemma for it (`guard_atom_value_n`, `PairEnvAtomMixed`), and the hand proof now uses that lemma too, so the frontiers are equal. Here the hand proof was the one to change: a generated proof cannot inline a module-local argument.

**F3. Generated proofs cannot mention the current module's matchers** (`checkNoOrphanMatcher`). The scalar outer reads, natural to write with a `match` on the variable, are a tactic (`cases`) in the generated term, and the outer function is a library table (`outerL`). Any future generated reader with case analysis meets the same rule.

**F4. H7 and I2 differ: the fragment is one private binder of either type.** H7 says one private *scalar*; I2's `nq` has a private *pair*. The joint route handles one private binder, pair or number (Fable's ruling), and refuses a second one by name. I record the disagreement and follow I2.

**F5. G7.4 needs more than the lifter.** A narrow lifter extension (a projection of a variable bound directly to `free`, in a constructor argument, lifted to `Prod.L.fstP x`) produces `Prod.L.mk p.fstP y`, but then `pqProj.good` and `pqProj.legal` are not generated (the goodness and legality generators don't know `fstP` in a result), and `source%` fails on `Prod.fst`. Per Fable's ruling the change is reverted, `pqProj` stays refused with the P11 message verbatim, and I3 is open. What it needs: a `fstP`/`sndP` case in the goodness, legality and source-extraction generators (and the edit to `Cleap/Meta/Lift.lean`, outside this brief's file list, which amends P11's refusal). A design round should decide whether projections in results are worth three generator cases.

**F6. Three refusal fixtures moved.** `G4Query.mixed` (pair then number) now gets the joint route's own error without its key; `G6OrderA/B`'s mixed query is now accepted in both import orders (test-checks §11 still diffs the two files); `G6Tests.qs` (an atom on a second binder, G5.0's shape) is read by the joint route, so the fixture for "joint readers refuse, with the command's name" is now an atom on fields of two pairs. The tests' intent is kept; their subjects changed.

**F7. What a second private unknown needs beyond T2.** For the graph: `realises_priv` extends by one private root; two need either an iterated extension (two `PubExt` steps, the second with the first private root in its earlier context, so its monotonicity premise is T2's case for real) or a `PubExt` over a list of private roots with pairwise disjoint footprints (H5's facts, now over private binders). The readers already carry multiple private bindings in `binds`; the operand representation needs nothing new (F1). For the negative side, A2's `free2` (merged during this step) gives absence for two private number unknowns by a checked refutation; that is the matching piece for graph *coverage* claims that say nothing is missing. The refusal `two` names the case.

**F8. The joint route does not yet state `graph_iff`.** U1 gave the G4 route an arithmetic restatement (`q.graph_iff`, `soundAtRead`, `coversAtRead`); the joint route emits the graph and its claims without it. Out of this brief's scope; U2's read step is where it belongs.

**F9. Other choices recorded.** `#logic_pair_source` accepts a number guard as the root (`N.L.guard g (.atom a) T`, `checkShape` edited, Fable B). On the private route no closed claim is derived from the graph (the closed claim is the source theorem; the message says so, Fable D). A route enum `GraphRoute.joint (pubs)` beside `.pair` and `.numbers`, with exhaustive matches; `isPairRoute` stays G4's `.pair` only (Fable C).

## 3. Proposals

1. (F5) Decide whether to support projections in results: three generator cases plus the lifter edit, or keep `(y, y)`-style results.
2. (F7) For two private unknowns, prefer one `PubExt` over a list of private roots with disjoint footprints to iterated extensions: one application, the same three premises.
3. (F1) Fold V14's all-field guard path into `GSAm`/`GCAm` once its pins can move.
4. (F8) Give the joint route `graph_iff` with U2.
