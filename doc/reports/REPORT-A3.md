# Report: step A3 (one certificate language; the linear checker's limits)

20 December 2026 · brief: `doc/TASK-A3.md` · design: `doc/NEGATION.md`, `doc/DESIGN.md` D43, `doc/reports/REPORT-A2.md`, `doc/reports/REPORT-R2-NEG.md` · code: `Cleap/Bridge/AbsCases.lean` (rewritten: one certificate language with one constructor per rule, one relation, one exclusion proof, admissibility defined by a checker, embeddings of R2's library, the vector form, divisibility, proposers, the library as a `RuleLib`) · tests: `Cleap/Bridge/AbsLibTests.lean` (new: T1–T7, K3, a three-atom refutation, axiom pins); `Cleap/Bridge/AbsCasesTests.lean` (A2's tests, moved to the new language, every pin unchanged); A1's `Cleap/Bridge/AbsTests.lean` and R2's `Cleap/Bridge/R2Tests.lean` unchanged · wiring: one line and one changed description in `Audit/Inventory.lean`, one file in `scripts/check-classical.sh` · trace: `doc/trace/A3.md` · review during the step: none needed (no difficulty or finding that called for Fable)

**Status: complete, A3.1 to A3.5.** No generated declarations, so nothing to re-pin. `AbsRules.lean` and the library part of `AbsSearch.lean` are not edited: R2's library stays as it is, as the compatibility library (K2), so step R3, which edits `AbsSearch.lean`, does not conflict with this step. Axioms: the soundness theorems depend on `propext` at most (`checkX_sound`, `refutesN_sound`, `parityOk_sound`, `AdmA.toX` pinned); `invariantX` and `absRuleA_iff_toX` on none; `findRefutN_exact` on `propext` and `Quot.sound` (no `Classical.choice`). A1's, A2's and R2's pins unchanged (criterion 2).

## 1. Decisions, theorems and tests

| Item | Where | Notes |
| --- | --- | --- |
| K1 one library, one recursion | `CertX`, `AbsRuleX`, `AbsRuleX.excl` | A2's `base` constructor is gone: each structural rule (`fail`, `choice`, `guardJoint`, `guardBody`, `letFree`, `caseZero`, `caseSucc`, `pairFst`, `pairSnd`) is defined once, as a constructor of `AbsRuleX` over extended subtrees. Exclusion is one induction (B2). |
| K2 compatibility (B1) | `Cert.toX`, `toX_root`, `toX_label`, `toX_roots`, `toX_text`, `absRuleA_iff_toX`, `AdmA.toX`, `libA_embeds`, `libA_adm_embeds`, `absRuleN_iff_absRuleX` | Root, scope, label and printed text preserved; the meaning (`AbsRuleA ↔ AbsRuleX` at the image) preserved both ways; admissibility preserved one way (K3). T7. |
| K3 two kinds of change | §2 below; `k3_wider` | Listed as table changes. |
| K4 signs | `admits`, `combineN`, `refutesN` | Inequalities take `l ≥ 0`, equalities any sign; `l = 0` skips the atom without reading its operands. T4, T5. Demand conditions: §3. |
| K5 admissibility by the checker | `libX.Adm := checkX c ρ e = true`, `checkX_sound` | No search in the definition. A supplied certificate is admitted by `ckX P hints` exactly when it checks. T1 (`t1_evidence`). |
| K6 exactness (B3) | `findRefutN_exact`, `findRefutN_none` | The fragment: refutations supported on one atom. §4. |
| K7 proposers | `Proposer`, `pairProposer`, `fmProposer`, `supplied`, `Proposer.orElse`, `absCertP?`, `ckX` | Only `refutesN`/`parityOk` (through `checkX`) are trusted; `absCertP?_check` says every proposal checks. Fourier–Motzkin added (cheap, about 60 lines): `free3` refutes three atoms over three unknowns that pairs miss. |
| K8 parity (B4) | `CertX.parity`, `AbsRuleX.parity`, `parityOk`, `parityOk_sound`, `parity_excl`, `findParity` | A separate rule; certificate = atom index and divisor. T2. |
| K9 several unknowns (B5) | `natCtx`, `lets`, `peel`, `varSplit`, `splitN`, `refutesN`, `freeN_excl`, `AbsRuleX.free2`, `refutes := refutesN 2` | Binder order: depth 0 is the innermost binding; atoms in `leadAtoms` order; a row per atom. A2's two-unknown rule is the instance `n = 2`, derived (`AbsRuleX.free2`). T1 (three unknowns). |
| K10 the case split | `letCases_excl`; T6 `t6_uniform` | Unchanged from A2; T6 certifies a match under a contradictory outer guard uniformly (`letFree guardJoint`). |
| K11 reads | `Proj`, `checkIndep`, `jointEmptyB` | Unchanged from A2. |
| T3 a store that admits a value | `t3_not_absent` | No certificate, and the absence is false. |

## 2. K3: changes to what counts as evidence (table changes)

A stronger checker would accept more certificates of the same relation. These are not that; each widens the declared evidence, so a table that enables these roots says more than R2's table did.

1. **`letFree` admits any checked subtree.** R2's `AdmA` admits under `letFree` only the subtree its bounds procedure produces; `checkX` admits any subtree that checks for every value of the unknown (`k3_wider`: `letFree(guardBody(fail))`). The relation was always the same (`AbsRuleA` holds for it); only admissibility widens.
2. **New roots**: `guardProj`, `letCases` (A2's), `freeN`, `parity`. A table enabling them declares new evidence.
3. **`freeN` multipliers are any checked vector**, not A2's fixed candidate family (K5).
4. **`guardJoint` is decided by `anyFalse` on the leading atoms** at the outer environment, as A2's checker did; unchanged from A2 but wider than R2's (which reaches `guardJoint` only through its bounds procedure).

## 3. K4: demand and decoding conditions, rule by rule

A zero multiplier omits a premise of the refutation. It never makes an operand optional: what each rule reads, it reads in full.

- **`guardAtom`, `guardProjAtom`, `guardProj`**: the atom's sum must decode (`linVal … = some s`) at the environment (outer, or the projection chain's) for the premise to apply; where it doesn't decode, the guard derives nothing there, so the rule holds.
- **`guardJoint`**: one leading atom false at `ρ` (`anyFalse`); an atom whose operands don't decode is not false (`anyFalse` decides `Holds`, which needs the sum).
- **`freeN`**: each atom with a non-zero multiplier must have its outer operands decode (`splitN … .rest = some r`), else `combineN` refuses (`none`, conservative refusal of unhandled operands). The unknowns' coefficients need no decoding: an unknown with a non-zero coefficient that an atom read is a total number (`splitN_val`). Atoms with multiplier `0` are not read. The sign condition is `admits`.
- **`parity`**: the chosen atom must be an equality with decoded outer operands; other atoms are not read.
- **`letCases`, `letFree`, `caseZero`, `caseSucc`**: the scrutinee is a variable whose value in `ρ` is checked (`caseZero`: `nzero`; `caseSucc`: `succ u`); `⊥` is covered by monotonicity (K10), not by a reading.
- **`choice`, `pairFst`, `pairSnd`, `guardBody`, `fail`**: read nothing.

The refusal of unhandled cancellation stays: `combineN` doesn't cancel a non-decoding operand against another.

## 4. K6: the fragment where the search is exact

**Fragment**: refutations supported on one atom (multiplier vector `unit len i l`). `findRefutN_exact`: if any such vector refutes, the default proposer (`pairProposer`) finds a refutation; `findRefutN_none`: when it finds none, no single-atom refutation exists. The fragment is decidable (`refutesN` at `unit cs.length i (±1)` for each `i`).

Pairs are tried (multipliers cancelling one unknown, every sign) but not claimed exact: a pair refutation may need multipliers outside the family when both atoms carry several unknowns. Outside the fragment an empty result is rendered "no certificate found" (`t1_reply`).

**The first proposer beyond pairs**: Fourier–Motzkin over the rows (`fmProposer`), added. It decides the rational relaxation in principle; with non-negativity rows for the unknowns it is what `refutesN`'s form needs. Its completeness is not proved; it is untrusted and its proposals are checked.

## 5. Design choices made in the step

1. **R2's library untouched.** The brief allowed editing `AbsRules.lean` and the library part of `AbsSearch.lean`. Leaving them as they are makes them the compatibility library K2 asks for, keeps R2's pins trivially, and avoids a conflict with step R3. The extended library is `libX : RuleLib` in `AbsCases.lean`, which now imports `NegTable` for the interface.
2. **Variable term index in `freeN` and `parity`** (premise `peel n e = some body`), so that inversion works on any term (`caseBody_bot`).
3. **Axiom hygiene.** `List.all`, `List.mem_range` and `jointFalse_iff` bring `Quot.sound`; own `allBelow`, `anyFalse`, `nth?` keep the soundness theorems at `propext`.

## 6. Proposals for `doc/NEGATION.md` and `doc/DESIGN.md`

1. **NEGATION.md, list of absence rules** (criterion 3): `guardAtom`, `guardProjAtom`, `guardProj`, `fail`, `choice`, `guardJoint`, `guardBody`, `letFree`, `letCases`, `caseZero`, `caseSucc`, `pairFst`, `pairSnd`, `freeN` (vector form; `free2` its instance), `parity`, each with its certificate's printed form (`CertX.text`) and its demand conditions (§3).
2. **Retire R2's library** once R3 and the reply path move to `libX`: `searchT` over `libX` with `ckX pairProposer`, and `Cert`/`AbsRuleA`/`AdmA` kept only as the image of `Cert.toX` in tests.
3. **Exactness for pairs**: a proof that `pairProposer` is exact for refutations supported on two atoms over one unknown is within reach; over several unknowns it needs a proposer that solves a 2×n system (or FM restricted to two rows).
4. **Search by root in `libX`**: `ckX` proposes one certificate and checks the table's roots after; a by-root search would report which enabled root failed.
