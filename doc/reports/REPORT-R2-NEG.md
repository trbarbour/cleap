# Report: step R2 of the December 2026 design round (the negative request meets the certificate trees)

20 December 2026 · brief: `doc/TASK-R2.md` · design: `doc/DESIGN.md` D43, D41 · Fable's ruling 1 (no escalation; `/mnt/project-files/r2/fable-ruling.md`) · code: `Cleap/Bridge/AbsSearch.lean` (new: admissible certificates, the search by root, the table search, all names, NEG4's leaves), `Cleap/Bridge/AbsRules.lean` (`Root`, `Cert.root`, `Cert.roots`), `Cleap/Bridge/LinBounds.lean` (new library module: the bounds moved from two examples), `Cleap/Bridge/NegTable.lean` (the generic layer over a rule library), `Cleap/Bridge/NegTableGen.lean` (`#logic_neg_table` reads the graph's record; `#logic_neg_show` reads a status holding a tree), `Cleap/Bridge/GraphGenPair.lean` (the graph's record; four realisation declarations), `Cleap/Bridge/Binder.lean` (`Binder.Exhaustive`, proved for every hole binder) · client: `Cleap/Bridge/R1Client.lean` · tests: `Cleap/Bridge/R2Tests.lean` (new), `Cleap/Bridge/R1Tests.lean` · trace: `doc/trace/R2.md` (TRACE R2; `doc/TRACE.md` is frozen at section 129 by the integration rules)

**Status: R2.1 to R2.6 done; C1 to C5 proved; T1 to T8 met; acceptance 1 to 3 met.**

**Disagreements with the brief, recorded.** The brief names this report `doc/reports/REPORT-R2.md`; that file is the report of the earlier step R2 (sort-safe products), so this one is `REPORT-R2-NEG.md`. The brief reserves section 131 of `doc/TRACE.md`; the integration thread's rules (after step I1) put new entries in `doc/trace/<STEP>.md`, so the entry is `doc/trace/R2.md`.

No registered claim's text changed. Nothing renamed (declarations moved to `LinBounds` keep their names and namespaces). `doc/DESIGN.md` and `NegReply.lean` not edited.

## 1. Decisions and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| B1, R2.1 | The checker takes the table (`TableChecker.check : Table L.Root → Env → Tm → Val → Option L.Cert`); it never filters one global answer. R1's `NamedChecker`/`onTable` stay (doc: superseded), for R1's statements | `NegTable.lean` |
| Fable item 0 | The generic layer is parametric in a rule library `RuleLib` (roots, certificates, `root`, `roots`, `label`, `text`, `scope`, admissible certificates `Adm` with their exclusion). The command uses `libA` (A1's roots, `AdmA`, every scope `noResult`); B9's fixture is a second instance; step A2 can add a library | `NegTable.lean` |
| B2 | A table is a duplicate-free list of roots (`Root`, 11 names, one per rule of `AbsRuleA`); proof trees are separate (`Cert.root`) | `AbsRules.lean` |
| B3 | Admissible certificates `AdmA`: as `AbsRuleA` except `letFree`, checked by `jointEmpty` with subproof `guardJoint` (number binder). `AdmA.toAbsRuleA`; `AbsRuleA.toAdmA` for a certificate without `letFree`. A table restricts roots only; subproofs come from the whole library; the message names a subproof's roots not enabled (T3). **Decision**: a table's declared evidence is "an admissible certificate with an enabled root" (forced: `noRule` carries `∀ r, ¬ holds r`, which an exact search establishes only for `AdmA`) | `AbsSearch.lean`, `NegTable.tableEv` |
| B5, C1 | `searchT rs ρ e`: roots in table order, the first with a certificate. `searchT_sound` (enabled root, admissible); `searchT_none` (an empty result excludes every enabled root) | `AbsSearch.lean` |
| B4, C2 | `rootCert? r`: by the head, subterms by `admCert?`. `rootCert?_iff`: a certificate is returned at `r` iff some admissible certificate with root `r` exists. `listT`, `listT_iff`: a root is listed iff it is enabled and applies; each listed tree checked (`listT_sound`). `admCert?_complete`: the one-certificate search is complete for `AdmA` | `AbsSearch.lean` |
| B4, C2 (reply) | The listing reaches the user with its exactness: `Explained.all_exact` (from `listing_exact`) says a listed root is exactly an enabled root that applies, where the listing was asked for and the checker's listing is exact; `Status.certified` carries a `Listing` (`notAsked`, `exact`, `inexact`), and an inexact listing (e.g. from `TableChecker.ofCheck`) is rendered as "found to apply … other rules may apply" (R2Tests T9). The `#logic_neg_show` readers report a status deeper than their bound as such, not as "does not reduce" | `NegTable.lean`, `NegTableGen.lean` |
| B6 | One certificate per subterm; no combinations. `admCertN` counts visits; `admCertN_fst` | `AbsSearch.lean`, T2 |
| B7 | Conclusion and knowledge as two fields: `Explained` has the `NegReply` (conclusion), `know : Knowledge` (`exact` / `notSupplied`, tied to `exactAt` per table and input), the checked tree and the listing as data | `NegTable.lean` |
| B8 | Knowledge not supplied + refutation: `excluded`, status `excludedUnknown` ("output excluded … rule applicability unknown"); exact + nothing found: `noRule`, or `excluded` with the direct exclusion labelled independent; `excluded_unknown`, `excluded_noRule`, `noRule_true`, `noCertificate_true` | `NegTable.lean`, T4 |
| B9 | `RuleLib.scope` per root; `Status.render` words a certified reply from it ("no result at this input" / "this value is excluded") | `NegTable.lean`, T5 |
| B10, C3 | `Binder.Exhaustive` (every admissible valuation where the binder is typed decodes to a total value); `holeB_exhaustive` for every hole binder, so `pairB_exhaustive`. `NegQuery` gained `b`, `env_dec`, `typed`, `exhaustive`; `NegQuery.total_iff`: `Total u ↔ ∃ σ, dom σ ∧ b.dec σ = u` (with the capability); `R2Tests.c3` for the generated query | `Binder.lean`, `NegTable.lean` |
| B11 | `Outcome.unattainable h noVal`: with the capability, status `unattainable` ("no valuation of the domain has this input"); without, `notTotal` ("the input is not total"); `reply_noVal` | `NegTable.lean`, T6 |
| B12, R2.5 | `#logic_graph` (pair route) writes one record per query (`GraphRecord` in `graphRecordExt`, written in the same atomic step): meaning `ctx, pub, env, body, opened`; evidence `envReads, pubTyped, real, realTyped, realNodup, envReal`. It now generates `q.real`, `q.realTyped`, `q.realNodup`, `q.envReal`. `#logic_neg_table` reads only the record (refuses by name if missing) and no longer calls `jointPartsOf` | `GraphGenPair.lean`, `NegTableGen.lean` |
| B13 | Unchanged; `reply`'s doc says the outcome is independent of the round and what a search-dependent answer will need | `NegTable.reply` |
| B14, C4 | `absRuleN_iff_absRuleA`, `absRuleN_iff_admA` (both directions), `AbsName.toRoot`, `AbsName.leaf`, `eq_leaf_of_root`; the explanation printed is `Cert.text` of the checked tree | `AbsSearch.lean` |
| C5 | The claim texts `NegSound qa.negRun`, `NegCoversRules qa.negRun` are unchanged (the definitions behind the names changed, as C5 anticipates). R1's evidence derived: `NegQuery.tableEv_leaves`, `R1Client.c5_evidence` | `NegTable.lean`, `R1Client.lean` |
| R2.6, acceptance 1 | `AbsRules`, `AbsSearch` and the new `LinBounds` are library (`bridgeModules`). `LinBounds` holds `Lin`, `Lin.compl` and their lemmas (from the NEG3 tests) and `Refusal`, `boundOf`, `boundEq` and their arithmetic (from NEG4's example), unchanged and under their old names | `Cleap/Meta/Inventory.lean`, `LinBounds.lean` |
| Acceptance 2 | No classical axiom; R1's and A1's axiom pins unchanged (their files pass). New pins: `searchT_none`, `listT_iff`, `c3`, `t5` (`propext`, `Quot.sound`) | pins |

**Library statements that changed** (Fable item 1): `Explains` (now takes knowledge and tree), `excluded_noRule`, `noRule_true`, `noCertificate_true`, `reply_unattainable_iff` (two arguments of `unattainable`), `Status` (now `Status C` with `certified tree all`, `excludedUnknown`, `notTotal`), `Status.render` (takes the library and the table's roots). `run_negSound`, `run_coversRules`, `certified_rel`, `reply_cuts`, `reply_outcome_round` keep their statement text (with the library argument).

## 2. Tests

| Id | Result | Evidence |
| --- | --- | --- |
| T1 | The pair of two failures: `absCert?` returns `pairFst`; the old filter with `[pairSnd]` gives nothing (`t1_oldFilter`); `[pairSnd]`, `[pairFst]` and both orders certify the enabled root first in the table; `listT` lists both | `R2Tests` |
| T2 | Depth-3 nested pairs of failures: one tree `pairSnd(pairFst(pairFst(fail)))`; the counted search visits 4 subterms of 15 (`t2_count`). On A1's largest tests: `outer` 1 visit, a choice of two absences 3 | `R2Tests` |
| T3 | Table `[pairFst]`, tree `pairFst(guardAtom)`: certified; message "uses library rules not enabled at the root: guardAtom"; `[guardAtom]` alone: nothing | `R2Tests` |
| T4 | `onlyAtom` (knowledge not supplied) with the user's refutation: `excludedUnknown`, never `noRule` | `R2Tests`, `R1Tests.t6_direct` |
| T5 | Fixture library `libV` (one rule `guardVar`, scope `valueExcluded`): `(2, 8)` at `(2, 7)` certified, worded "this value is excluded"; `(2, 7)` is derived there (`t5_result`) | `R2Tests` |
| T6 | `(⊥, 7)`: `unattainable` with the capability, `notTotal` without (`qaNoCap`); `(0, 7)` (attainable, empty graph): certified | `R2Tests` |
| T7 | `#logic_neg_table qz` with no graph record: refused by name; `#logic_graph qz` with an injected failure (`#e8_rollback`): nothing kept, no extension entry (so no record), the retry adds 13 declarations; after the request, the table is accepted. The test-only option itself may be set only in fixture modules (E9 W5), so the failure is injected through `#e8_rollback` | `R2Tests` |
| T8 | R1's four faults: mislabelled checker refused (diagnostic now by root), foreign cut absent, `(⊥, 7)` never certified, `onlyAtom` never "no rule applies" (`t8`). One outcome changed by design: R1's T6 with a refutation was `noCertificate`, now `excludedUnknown` (B8) | `R2Tests`, `R1Tests` |

## 3. Generated, by hand, proposed

| Facility | Generated | By hand | Proposed |
| --- | --- | --- | --- |
| Table, spec, rules, run, claims, reply | `#logic_neg_table` | — | — |
| Graph record and realisation declarations | `#logic_graph` | — | the number route writes a record too |
| Binder capability | instance argument in the generated query | `holeB_exhaustive` (library) | number binder (`numB`) |
| R1's evidence for leaf tables | — | `c5_evidence` (one line from `tableEv_leaves`) | — |
| Fixture library (B9) | — | `libV`, `ckV` in tests | — |

## 4. Findings

**F1. Root selection is what a user expects only with the library message.** With `[pairFst]` the tree `pairFst(guardAtom)` is certified though `guardAtom` is not enabled. Without B3's message a reader would take the table as a restriction on every rule. The message is printed; a recursive restriction would be a second kind of table (B3).

**F2. Cost.** The search for one certificate visits at most one node per subterm along the first successful path, plus the failed attempts on the way (`admCertN`); on A1's largest tests it visits 1 and 3 nodes. The bound "visits ≤ size" was not proved (proposed below). The per-root search adds one call per enabled root.

**F3. Which binders have B10.** Every hole binder (`holeB`, so the pair binder and G6's number read by its hole), because `HoleScalar.gr_onto` makes every well-typed root hold a value. The number binder `numB` should have it by `numeral_of_admissible`; not done (not needed by R2's queries).

**F4. Declared evidence is narrower than validity at `letFree`.** A valid `letFree` certificate whose universal is not decided by `jointEmpty` is not admissible, so a table with `letFree` may say "no rule applies" where `AbsRuleA` holds. That is exact for the admissible library, and stated so; the case-split certificate of the review stays with step A2.

**F5. Generated constants changed type under unchanged claim text.** `qa.negChecker`, `qa.negTable`, `qa.negSpec` (and the rest) now have the library's types; `NegSound qa.negRun` reads the same.

**F6. `#logic_graph` emits four more declarations per pair query** (`real`, `realTyped`, `realNodup`, `envReal`); every pinned "added" list and rollback count on the pair route moved (G4Query, G6OrderA/B).

## 5. Proposals

1. Prove `(admCertN ρ e).2 ≤ size e` (the "no products" statement as a theorem).
2. Give the number binder B10 (`numB`), and let the number route write a graph record.
3. Join A2's `CertX` with `libA` as a second `RuleLib` (REPORT-A2 proposal 6), so a table can enable A2's roots.
4. Remove R1's superseded `NamedChecker`/`onTable` in a cleanup round.
