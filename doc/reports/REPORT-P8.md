# Report: step P8 (a constrained pair through the running search)

19 December 2026 · brief: `doc/TASK-P8.md` · design: `doc/DESIGN.md` D36, D41, D42, L14, L17, Q24, Q27 · code: `KicsLean/Branch.lean` (the laws of `BranchTerm`), `KicsLean/BranchTransport.lean` (their transport), `Cleap/Std/ProdBranch.lean` (new), `Cleap/Std/Prod.lean`, `Cleap/Meta/Connect.lean` (`liftOwners` only), `scripts/check-owner-imports.sh` · tests: `Cleap/Bridge/PairRunP8.lean`, `Cleap/Bridge/PairRunP8Source.lean` (new), `Cleap/Bridge/ProdOwnerOnly.lean`, `Cleap/Bridge/ClaimsTypingTests.lean` · trace: `doc/TRACE.md` §82 · review during the step: Fable (one ruling, F2)

**Status: complete for P8.1 to P8.6.**

> **A pair program runs.** `constrainedPair` (under the atom `x ≥ 1`, the pair of the hole `x` twice) is certified, source-sound and covered at the default schedule against the source term `let x := free; (x ≥ 1) &> (x, x)` through the registered pair encoding, so it is `Correct`. Each claim is an application of the general theorem (`Certified.of_good_typed`, `SourceSound.of_semA`, `coversObs_of_derivation'`) at the product type: no theorem special to pairs stands between the instances and the claims.

`Certified`, `SourceSound`, `Covered`, `Simulates`, `TermTyping` and the product's goodness are unchanged. The search, the store and `Derive.lean` are untouched (S9's).

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| G1 (P8.1) | Done. The laws at every scope in the class; the scalar proofs already had that form and are unchanged; transport generalises in one line; the generated instances come from transport, so `Connect.lean`'s emitted proof is unchanged. Closed laws: `BranchTerm.erase_good_nil`, `realize_good_nil` | `Branch.lean`, `BranchTransport.lean` |
| I1 | Done. `i1_erase`: a top-level pair of two root holes passes with the closed law | `PairRunP8.lean` |
| I2 | Pinned as a comment with the goal, and `i2_not_closed`: the child field `arg 0 x` is not good at `[]`, so the closed law can't be applied in the `mk` case below the choice | `PairRunP8.lean` |
| G2 (P8.2) | Done. `instBranchProbe`, `instBranchTerm` for `Prod.L α β`, generic in the fields, in the owner, exported by `Cleap.Std.Prod` | `ProdBranch.lean` |
| I6 | Partly: the instances are the owner's (module added to `liftOwners` and to CO1's owner list; seen through the public module alone, `ProdOwnerOnly.lean`). A `Prod.L` runtime instance declared elsewhere is **not flagged** today (F8) | |
| M3 | Done. `instLawfulAlts` from P3's `Prod.L.AW` and the fields' `LawfulAlts` | `ProdBranch.lean` |
| G3 (P8.3) | Done. `scopeT`; `scope_erase_good`, `scope_realize_good`, `scope_certified`; its run `scope_round` (round 3: both alternatives of `x`, `y ≥ 1` posted, witnessed) and `scope_answers` | `PairRunP8.lean` |
| G4 (P8.4) | Done. `cp_certified` | `PairRunP8.lean` |
| G5 | Done. `cp_round1` (round 1, fee slice 0: one witnessed candidate); `cp_witnessed_model`: at every witnessed entry of every stream, one valuation holds, meets `ModelCert` at the raw columns, and gives **the probe's own value** the instance `(k, k)` with `x` decoding to `k ≥ 1` | `PairRunP8.lean` |
| I3 | Done. `i3_raw`: columns `[x]`, model `[1]`, value the pair of the hole `x` twice | `PairRunP8.lean` |
| I4 | Done. `i4_three`: a solver proposing `[3]`; `joint_of_leaf` at the probe's value; both fields decode to three | `PairRunP8.lean` |
| I5 | Every pinned test unchanged except one, listed in F7 | build |
| G6 (P8.5) | Done. `unifyX`, `unifyY`: `unify_semA`, `unify_witnessed`, `unify_same` (the same represented pairs as `constrainedPair`), runs `unifyX_round2`, `unifyY_round2` | `PairRunP8.lean` |
| G7 | Done. `contra_semA` (no valuation at all gives a value), `contra_no_witness` (no entry of any stream is witnessed), `contra_round2` (exhaustive with no candidate from round 2) | `PairRunP8.lean` |
| G8 (P8.6) | Done, each on its own: `cp_sourceSound`, `cp_covered`; `cp_correct` derived | `PairRunP8Source.lean` |
| Checks | `lake build --wfail`, `lake test` (R9: 0 need `Classical.choice`), `check-forbidden`, `check-classical`, `check-compat`, `test-checks`, `check-source-deps`, `check-owner-imports` pass | CI |

## 2. Design findings

**F1. Every field type could prove the laws at every scope (M1, Q24).** `N.L.erase_good` and `Bool.L.erase_good` were already stated for any `Γ`; only the class narrowed them. Transport took a one-line change. No client could prove only the closed law, so no separate requirement for field types was needed.

**F2. A third law: a hole has no atom guard (against the brief's "the two laws"; Fable's ruling).** `BranchTerm` gains `noAtom_hole : NoAtom (hole i)`. The pair's probe at a decided pair hole is the generated binding probe, which probes the **fields' holes** with their binding probes. Proving `assume_extends` and `LawfulAlts.need_le` there needs the field's binding probe at a hole to be its branch probe, and nothing in the class related them. Every instance already satisfies it (`N.L`, `Bool.L` by `.hole`; transport by `RefHom.hole`). Rejected: a law that a hole's probe is never `assume` or `need` (two facts, less uniform), and probing field holes with the fields' branch probes (the same obligation moves into `bprobe_cases`). Fable: acceptable, record and propose for DESIGN; nothing for Tim.

**F3. What the product's probe decides that a scalar's doesn't (M4).** Two things. **Order**: left field, then right (`bseq2`, the branch form of `Probe.seq2`), so a post, clash, demand or assumption of the left field is the pair's, and the right field is probed only when the left is a value; a guard above the pair is probed first. **The pair hole**: it asks nothing of the log; it is the binding probe of the hole, its fields being holes.

**F4. M5's valuation came from the search's own theorem.** `cp_witnessed_model` is `Certified` (that is, `searchIStages_cert`) followed by the program's meaning (`cp_semA`); `i4_three` is `joint_of_leaf` at the probe's value. Nothing more was needed (D36).

**F5. Coverage was not blocked; two things beyond M2 were needed.** The run theorems need `LawfulBProbe` (added for pairs in the owner, from the fields' and P3's order) and a derivation. The generic derivation, `derivation_of_semA`, needs a `DemandBound` instance, which pairs don't have; `Derive.lean` is S9's, so the two-step derivation (root posts `x ≥ 1`, leaf) is written by hand (`cp_derivation`).

**F6. What the generator would have to emit for a pair query.** Today it emits `typed` for a pair result but no `good` (`hPairRes`). For a pair query it would emit: `good` (the owner's `Good`, by the same walk as for scalars with `Good.mk`); `bbranching` from `Prod.L.AW` through `bbranching_of_aw` (as `cp_bbranching`); `R` from P3's order; and, once `DemandBound` exists for pairs, `keyCons` and `legal` so that `derivation_of_semA` replaces the hand derivation. Registration of `source` for a pair is still refused by the constructor check (REPORT-P7 F5).

**F7. One pinned test changed (I5).** `ClaimsTypingTests` W4 pinned the refusal "has no search instances for its result type" for the pair-valued `hPairRes`. With the owner's `BranchTerm` the claim is now stated and proved (`hPairRes_cert`, goodness by hand per F6).

**F8. The owner check doesn't see an instance no claim selects (I6, D42).** Y7's check (`checkSelectedInstances`) runs on the instances a generated query's claims select. No pair-valued query has generated claims yet, so a `Prod.L` runtime instance declared outside the owner's modules isn't flagged. CO1 catches only imports of the internal module.

**F9. Q27, M8.** Every atom here is on a number root; the alias case posts through the representative as S6/S7 built it. A projection of an unopened pair is left to S9.

## 3. Proposals (for the next design round; `doc/DESIGN.md` not edited)

1. **K7/Q24:** record `noAtom_hole` as a law of `BranchTerm`, and the laws `erase_good`, `realize_good` at every scope (F1, F2).
2. **D42:** the owner's modules for the product now include `Cleap.Std.ProdBranch`; record `LawfulBProbe` and `LawfulAlts` as the owner's (F5).
3. **After S9:** a `DemandBound` instance for pairs in the owner, so that coverage of a pair query is derived (`derivation_of_semA`), not written by hand (F5).
4. **Generator:** emit `good`, `bbranching` and `R` for a pair result (F6).
5. **Owner check:** an environment walk, independent of claims, that flags a runtime instance on an owned lift declared outside its owner (F8).
