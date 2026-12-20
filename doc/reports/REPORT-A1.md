# Report: step A1 (absence by inversion: a library of rules; bounds with false and intervals)

20 December 2026 · brief: `doc/TASK-A1.md` · design: `doc/NEGATION.md`, `doc/DESIGN.md` D43, `doc/REVIEW-G3-NEG4-G4-V14-V15-P14-E8.md` (NEG4.3, NEG4.4), `doc/reports/REPORT-NEG4.md` (F3, F4) · code: `Cleap/Bridge/AbsRules.lean` (new: the rules, indexed by certificate; their exclusions; the bounds procedure for a private binding; the checker; the absence specification with the library), `Cleap/Bridge/NEG3Complement.lean` (`Lin` gains `ff` and `iv`; `Lin.compl` returns a list of alternatives), `Cleap/Bridge/NEG4Atom.lean` (equalities translated; *false* instead of the `emptyOnNat` refusal) · tests: `Cleap/Bridge/AbsTests.lean` (C1–C5, T1–T5); T6 is `Cleap/Bridge/NEG4Tests.lean` and `Cleap/Bridge/G4Query.lean`, unchanged in their absence tests · wiring: two example lines in `Audit/Inventory.lean`, two files in `scripts/check-classical.sh`; NEG4's T7 adjusted to the new translation (below) · trace: `doc/TRACE.md` §123 · review during the step: none needed (no difficulty or finding that called for Fable)

**Status: complete, A1.1 to A1.4.** No generated declarations were added, so `Cleap/Bridge/AuditAll.lean` needed no re-pin. Axioms: `Lin.compl_spec` and NEG3's pinned theorems (`negRun_complement`, `atom_exactSplit`, `probeRun_not_exact`, …) depend on no axiom, as before; every theorem of the rule library depends on `propext` at most (`AbsRuleA.excl`, `absCert?_sound`, `srcLin_truth`, `absent_of_cert`, `c3_rule`, `t1_not_absent`, `t4_meaning` pinned). No classical axiom; `omega` was avoided; NEG4's axiom pins are unchanged (criterion 1).

## 1. Decisions, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| L1 | Done. Each rule is a constructor of `AbsRuleA c ρ e`, with an exclusion lemma by inversion of `Derives` (`fail_excl`, `choice_excl`, `guardJoint_excl`, `guardBody_excl`, `letFree_excl`, `caseZero_excl`, `caseSucc_excl`, `pairFst_excl`, `pairSnd_excl`; together `AbsRuleA.excl`). No rule enumerates outputs. Invariance under public agreement: `invariant` for every certificate, and `fail_invariant`, `choice_invariant`, `guardJoint_invariant`, `letFree_invariant`. | `Cleap/Bridge/AbsRules.lean` |
| Indexing | Step R1 had not merged, so the relation is local and indexed from the start, by a **certificate tree** `Cert` rather than a flat name (§4). NEG4's two rules are its leaves `guardAtom`, `guardProjAtom`, with NEG4's premises; their exclusion is NEG4's `AbsRule.excl`; `AbsRuleA.ofAbsRule` embeds NEG4's relation. | same |
| L2 | Done: `fail`, `fail_excl`. | same |
| L3 | Done: `choice` needs both alternatives; T2 shows one isn't enough. | same; `t2` |
| L4 | Done: `guardJoint` over the **leading atoms** of a term (its outermost chain of guards whose conditions are atoms, `leadAtoms`), premise "not all hold", with no requirement that one is false. `c3_no_single`: each conjunct of C3 alone is satisfiable. | same |
| L5 | Done: `letFree` takes `∀ u, AbsRuleA c (u :: ρ) body` with **one** certificate `c` for every admissible `u`; every approximate value is admissible, `⊥` and partial numbers included. Discharged by `jointEmpty` (§2 F1), never by enumeration. | same |
| L6 | Done: totality is in `Excl`'s statement (`∀ v, Total v → ¬ Derives ρ e v`) and in every exclusion; `pairFst`, `pairSnd` say "total"; T3 has the partial observation. | same; `t3` |
| L7 | Done: `caseZero`, `caseSucc` on a `match` whose scrutinee is a number variable, by its value in the environment. The successor branch sees an approximation of the predecessor, lifted by `Derives.env_mono`. | same; `c4_case`, `c4_caseSucc` |
| L8 | Done: `Lin.ff`, `Lin.iv lo hi`; *true* is `ge 0`. `Lin.compl : Lin → List Lin`, alternatives of which one holds; `iv (lo+1) hi` has two, `iv 0 hi` one, `ff` has `[ge 0]`, `ge 0` none. `Lin.compl_spec` (both directions, no axiom). NEG3's `negRun` has one residual per alternative; its theorems keep their statements. | `Cleap/Bridge/NEG3Complement.lean`; `c5_compl` |
| L9 | Done: `toLin` translates `c · x + k = 0` to the singleton `-k / c` where `c` divides `-k` with a natural quotient, else *false* (`boundEq`, `divSingleton`, `boundEq_holds`). A term over another ID is refused by name (`otherId`); a zero coefficient is refused (`constant`). | `Cleap/Bridge/NEG4Atom.lean`; `t4` |
| L10 | Done: `toLin_truth` keeps the decoding premise on every case (`≤`, `=`, *false*); cancellation (summing coefficients) is applied only to terms over the root, whose read is on both sides of the lemma. At the source, `srcLin` reads every other operand in the environment and gives *false* where one doesn't decode. | `toLin_truth`, `srcLin_truth`; `t5_runtime`, `t5_source` |
| C1 | Done: exclusion and invariance of L2, L3, L4; `c1_fail`, `c1_choice`. | §C1 |
| C2 | Done: `letFree_excl`, `jointEmpty_sound`. | `AbsRules.lean` |
| C3 | Done: `c3_rule` for **every** body and every input (the body is never inspected), `c3_excl`; from the checker with an unbounded generator as the body, at every input (`c3_checker`, `rfl`); `c3_absent` at every numeral; `c3_absent_spec` through the absence request. | `AbsTests.lean` |
| C4 | Done: L6 (`pairFst_excl`, `pairSnd_excl`), L7 (`caseZero_excl`, `caseSucc_excl`). | `AbsRules.lean`; `c4_case`, `c4_caseSucc` |
| C5 | Done: translation with meaning kept in both directions (`toLin_truth`, `srcLin_truth`); complement correct (`Lin.compl_spec`). | `t4_meaning`, `c5_compl`, `c5_src` |
| T1 | Done: `1 ≤ y ∧ y ≤ 1`: the checker returns nothing, the joint premise fails at `y = 1` (`jointEmpty_complete`), the result `1` is derived at every input, and no certificate of any rule exists. | `t1_not_absent` |
| T2 | Done: `failed ? 0` is not absent. | `t2` |
| T3 | Done: `(0, failed)` has no total result (`pairSnd fail`), and `(0, ⊥)` is derived. | `t3` |
| T4 | Done: `2x − 3 = 0` is *false*; `2x − 4 = 0` and `−3x + 6 = 0` are `{2}`; `x = 0` and `2x = 0` at endpoint zero are `{0}`; `x + y = 0` is refused (`otherId`). Meaning at every valuation (`t4_meaning`). At the source, `2y = 3` under a private `y` is certified absent at every input, `2y = 4` is not (`c5_src`). | `t4`, `t4_meaning`, `c5_src` |
| T5 | Done: at run time `x + y − y ≤ 0` is refused, not cancelled (`t5_runtime`). At the source `y + x − x ≤ 0` at `x = ⊥` is *false* (the naive cancellation `y ≤ 0` is satisfiable), at `x = 3` it is `y ≤ 0` (`t5_source`). | §T5 |
| T6 | Done: `NEG4Tests.lean` (B4, `absent_of_check`, …) and `G4Query.lean` build unchanged. NEG4's T7 changed in its translation pins only (§4). | — |
| Criterion 1 | Met (pins above). | — |
| Criterion 2 | Met: `doc/NEGATION.md` not edited; §3 proposes the list. | — |

## 2. Design findings

**F1. What discharges L5's universal, and how far it reaches.** The procedure is `jointEmpty ρ body`: take the leading atoms of `body`; translate each to a bound on `y` with the outer variables read in `ρ` (`srcLin`); meet the bounds (`Lin.meetAll`, a single interval `[max lo, min hi]`); check it empty (`Lin.isEmpty`). Soundness (`jointEmpty_sound`) gives the joint rule at **every** `u`, `⊥` and partial numbers included: an atom that reads `y` is false at a non-number, so a partial `u` passes no leading atom. Completeness for its fragment (`jointEmpty_complete`): if every leading atom translates and the meet is non-empty, `y = lo` passes them all. This is Helly's theorem in one dimension, which is why a single meet suffices and pairwise checks would too. Its reach: (a) one private number variable; (b) atoms in a leading chain of guards, not atoms behind a `let`, a `case` or a choice inside the body; (c) the private variable's coefficients must not sum to zero (refused as `constant`), and an atom that doesn't read `y` is refused (`noRoot`), though such an atom is decided at `ρ` and could be added as a constant bound; (d) outer variables are any number variables of the environment, so `y ≤ x ∧ x + 1 ≤ y` is certified at the inputs `0`, `5` and `⊥` (`outer_checker`): the bound is computed per input. A proof for every input at once is by the rule (as `c3_rule`), not by evaluating the checker on a symbolic input, since `srcLin` computes with the input's numeral.

**F2. A certificate is a tree, not a name.** With nesting rules (choice, a guard's body, a private binding, a case branch, a pair component) the rule that licensed an absence is the tree of rules, `letFree guardJoint` for C3 and `choice (letFree guardJoint) fail` for C1. Indexing the relation by the tree makes "the rule named is the rule proved" (R1's P1) hold for the whole explanation, not only its root: `absCert?_sound` concludes `AbsRuleA c ρ e` at the very `c` returned. A checker with two labels exchanged can't satisfy that statement. The uniformity in L5 is the index: one certificate for every `u`, which a premise `∀ u, ∃ c, …` would not express.

**F3. Where totality had to be assumed.** Only where the brief puts it. Every exclusion is over total values; `pairFst`/`pairSnd` would be false over partial values (T3). The successor branch of a `match` needed no totality of the input: it uses the environment's monotonicity (`Derives.env_mono`) to lift the predecessor's approximation. The private binding needed no totality either: partial values of `y` are covered by the procedure's demand on `y`.

**F4. `Lin`'s complement had to become a list.** The complement of `lo ≤ x ≤ hi` with `lo > 0` is `x ≤ lo − 1 ∨ x ≥ hi + 1`. `Lin.compl : Lin → List Lin` (alternatives, `[]` for *true*) replaced `Option Lin`; `negHolds` is "some alternative holds", and NEG3's runs, claims and pins kept their statements and axiom profile (no axiom), because membership was handled by `List.Mem`'s constructors (`List.mem_singleton` brings `propext`).

**F5. Which rule the next query will want.** (a) The joint rule over the atoms the body reaches through `let` and `case`, not only a leading chain: G4's pair query guards behind a `let` of a projection (NEG4's `guardProjAtom` shape), so `srcLin` should read a pair's first field the way `guardProjAtom` does. (b) A private binding whose body is a choice: `let y := free; (A ? B)` is absent when, for every `y`, both are; distributing `letFree` over `choice` is sound and keeps one certificate per branch. (c) Two private numbers: the meet is then a two-variable problem, out of scope here (the brief's "general linear stores"); the exact store's closer is the obvious procedure. (d) An atom that doesn't read `y`, as a constant bound (F1 (c)).

**F6. R1's indexed relation and this one meet at the leaves.** When R1 merges, `AbsRuleN n ρ e` for NEG4's two names is `AbsRuleA` at the leaves `guardAtom` and `guardProjAtom`. The smallest join: R1's name type gains the new names (or `Cert` replaces it), and its checker delegates to `absCert?`; R1's reply carries the tree.

## 3. Proposals for `doc/NEGATION.md` and `doc/DESIGN.md`

1. (L1–L7) `doc/NEGATION.md`: the absence rules, each an inversion lemma of `Derives` with an exclusion over total values and invariance under public agreement:
   - a false atom at the head, on number variables or on a pair's first field (NEG4);
   - `failed`;
   - a choice, both alternatives absent;
   - a guard in front of an absent body;
   - the leading atoms of a term jointly unsatisfiable (no single one need be false);
   - `let y := free; body`, `body` absent with one certificate for every value of `y`, discharged for a number `y` by the meet of the leading atoms' bounds;
   - a `match` on a number variable, the selected branch absent;
   - a pair, one component without a total result (absent as a total request only).
2. (F2) D43: a certificate of absence is a tree of rule names, and the relation is indexed by the tree; the explanation printed is the tree the theorem names.
3. (F4) `doc/NEGATION.md`, the bounds: `Lin` has *false* and intervals; the complement of a bound is a list of alternatives (an interval away from zero has two).
4. (L9, L10) An equality translates to a singleton or *false*; a term over another ID is refused, never cancelled; an operand read in the environment that doesn't decode makes the atom *false*.
5. (F5) Next: the joint rule through `let` of a projection and `case`; `letFree` over `choice`; two private variables via the exact store.

## 4. Brief and design disagreements

- **Certificate tree, not a flat name.** The brief says "`AbsRuleN` if R1 has merged; otherwise a local indexed relation with a note". The local relation is indexed by a tree (`Cert`) for F2's reason; its leaves are NEG4's two names. Reversible: forgetting the subtrees gives a root name.
- **NEG4's T7 changed in two pins.** `x ≤ −1` was refused as `emptyOnNat`; with *false* in `Lin` (L8) it translates to *false* (`t7_xLeNeg1` now states that, with falsity at every valuation). `x = 0` was refused as `equality`; L9 translates it to `{0}`. The refusals `equality` and `emptyOnNat`, and `emptyOnNat_false`, are gone; `Refusal.noRoot` is new (source atoms). `ofLin` returns `Option LinAtom`, since a proper interval is two atoms. NEG4's absence tests (T6) are untouched.
- **`guardBody`** (a guard in front of an absent body) is not in the brief's list; it is one inversion line and lets a second guard's false atom be found behind a first. Small and reversible.
- **The joint rule's scope** is the leading chain of atom guards (F1 (b)); the brief left the form open.
- **The earlier step A1's report** (the three-part audit, 15 December) was at this path; PR 223 reused the name A1 for this step and replaced its brief. The old report moved to `doc/reports/REPORT-A1-audit.md`, and the five references to it (`doc/CHECKS.md`, `doc/TRACE.md` §14, `doc/TASK-E1.md`, `scripts/check-classical.sh`, a comment in `Audit/ExceptionData.lean`) follow it.
- **New modules are examples**, not bridge library modules: `AbsRules.lean` imports `NEG4Atom.lean`, an example, for the bounds; so does NEG4's reply module. If the bounds move into the library, the rule module can follow.
