# Report: step U1 (a theorem about a run: indexed rounds, one derivation, the returned model)

17 December 2026 · brief: `doc/TASK-U1.md` · design: `doc/DESIGN.md` D36, D40, L19, L24, Q20, Q26 · review: `doc/REVIEW-107-116.md` §§1–2 · code: `KicsLean/IndexedRounds.lean` (new), `KicsLean/Schedule.lean` (the threshold) · tests: `Cleap/Tests/IndexedRounds.lean`, `Cleap/Tests/RunTheorem.lean`, `Cleap/Tests/RunGenerated.lean` · trace: `doc/TRACE.md` §50

**Status: complete, U1.0 to U1.5.** One hypothesis of N3 is not discharged for the generated query (Z7): the common branching bound (F3).

- Every new theorem depends on at most `propext` and `Quot.sound`; the axioms are pinned. The new module is on the migration list of `scripts/check-classical.sh`. No audit pin moved.
- The fixed statements (`schedule_witnessed`, `witnessed_of_derivation`, `local_discovery`, `searchPStages_complete`, `searchPStages_present`, `searchP_witnessed`, `branch_witnessed`) are unchanged. `schedule_witnessed` is now proved from the threshold lemma.

> **A run witnesses the derivation's leaf from one stage on, and the returned numbers are a certificate.**
>
> - Rounds are indexed. The schedule gives each index its stage and its solver. The old runner is the constant case, round for round.
> - One derivation, taken once at fuel `n`, is carried to every later term. Under a branching bound common to those terms, one stage `J` serves the whole run: every round from `J` on has the leaf witnessed, and the stream holds it, tagged with index and fuel.
> - With stopping on, the run has the witness, or it stopped at an exhaustive round whose candidates cover the derivation's solution.
> - The returned model agrees with a valuation that holds for the branch, on every column the log lists. For a branch with two models, the other model is rejected; presence alone accepts both.
> - A reference solver of fixed radius `r` returns only models in `[-r, r]`, at every budget. So the old runner, given one reference solver, never witnesses a leaf whose models lie outside its box.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| N1 | Done. The indexed runner at a constant solver, with the index forgotten, is `searchPStages` over the mapped stages | `ISchedule`, `ISchedule.const`, `searchIStages`, `IRounds.forget`, `searchIStages_const` |
| N2 | Done. The threshold mentions no term; `schedule_witnessed` is reproved from it, its statement unchanged | `schedule_threshold` (`KicsLean/Schedule.lean`) |
| N3 | Done | `run_witnessed`, through `JDerivation.refine` (`JDerivation.mono` at `P.refines`) and `witnessed_of_derivation` |
| N4 | Done, stopping off: the witness at every round `J ≤ j ≤ k` of a run over `0, …, k`, tagged `(j, 2 ^ j)` | `run_stream`; `searchIStages_of_round`, `searchIStages_mono` |
| N5 | Done, stopping on: the witness at some round from `J` on, or the last snapshot exhaustive, with every candidate witnessed and one covering every instance of the derivation's value under its valuation | `run_stream_stop`; `searchIStages_of_round_stop`, `searchIStages_last`, `searchP_covers_later`, `searchP_exhaustive` |
| N6 | Done, for a non-empty log | `ModelCert`, `branch_witnessed_model`, `searchP_witnessed_model` |
| N7 | Done | `two_certificate` (`Cleap/Tests/IndexedRounds.lean`) |
| Z1 | Done. A chain of `n` binary choices (frontier `2 ^ n`) beside `2x = 8`. One derivation at fuel 0; the run theorem applies; the rounds are never exhaustive, nodes grow with the stage, the witness `[4]` from stage 5 on | `zR`, `z_branching`, `z_run`, `z_stages`, `z_stream_8` (`Cleap/Tests/RunTheorem.lean`) |
| Z2 | Done, for **every** stage, not only the ten evaluated: the leaf is never witnessed at radius 3, whatever the credit | `refSolverC_model_le` (`KicsLean/IndexedRounds.lean`); `z2_label`, `z2_unwitnessed`, `z2_stream` |
| Z3 | Done, with a deviation (F8). An atom on a pair-typed column is refused, with its reason, at all ten stages. A leaf whose exact store is not built is unresolved at every credit | `z3_rounds`, `z3_label`; `leafLabel_unbuilt` |
| Z4 | Done. Rounds 3, 5 and 6 at the same fuel: the stream tags the two witnesses `5` and `6`; forgetting the index leaves two entries with fuel 64 | `z4_stream`, `z4_forget` |
| Z5 | Done. The run stops at stage 4, its first exhaustive round (the brief expected about 5), whose one candidate is witnessed | `z5_run` |
| Z6 | Done | `sib_run`, `sib_stream`, `sib_stream_8` |
| Z7 | Done, with one hypothesis left (F3). N3 on a `@[logic]` query with an atom and a recursive sibling | `z7_run`, `z7_stages` (`Cleap/Tests/RunGenerated.lean`) |

## 2. Design findings

**F1. Index and fuel tag different things (I3, D40).** The fuel says which program the presence claim is about: `searchIStages_present` concludes `semA σ (P n root) = .value v` for the entry's fuel `n`. The index says which solver configuration found it. `z4_forget` shows two entries that forgetting the index makes indistinguishable. The index alone is enough once the schedule is known, since the fuel is `(sch.stage j).fuel`. **Recommendation:** tag with the index; keep the fuel in the tag for consumers that don't hold the schedule. Don't replace the fuel by the index in the statement of a presence claim.

**F2. The fixed solver fails for a structural reason, at every budget (D40, H3).** `refSolverC_model_le`: every model the driver returns with the reference solver of radius `r` lies in `[-r, r]`, for every closer and every budget. Any model leaf was proposed by the solver on some store (`solveW_model_proposed`); a closer only closes; the box proposes points of the box. Z2 follows for all stages from this and the store's only model `x = 4`. This strengthens H3 (`refSolverC_not_progress`) from one solver to the runner: increasing credit alone never helps.

**F3. The common branching bound is the costly hypothesis (I5, Q20).** In Z7 the generator discharges `Refining` and goodness. Typing and the lifted type's `LawfulBProbe` take a few lines by hand (F6, F7). The branching bound across all fuels is left as a hypothesis of `z7_run`.
- Typing does not give it. `CtorOK` allows any arity-0 constructor at a branch site, so a typed term can have a choice of any width.
- What would give it: a syntactic arity invariant of the generated code (every choice has at most `A` alternatives; a hole narrows to its type's constructors), generated like goodness, by the same walk. For programs over `N` and `Bool` built from `<|>`, `A = 2`.
- Weakening (later step): `local_discovery` uses the bound only through `width A d`, the nodes of depth at most `d`. A bound on branches within depth `d` of the root, for each refined term, would serve. Since refinement keeps the probes of nodes that don't cut, I expect the bound need only be checked where the earlier term cut; not proved.

**F4. Stopping before the derivation's fuel is harmless (N5).** With stopping on, the run may end at an exhaustive round whose fuel is below `n`. Coverage still holds: an exhaustive round covers every later fuel (`searchP_covers_later`), and the derivation carried to `max n (2 ^ j₀)` gives the solution there (`branch_sound`). N5 needs goodness and typing at every fuel for this, which N3 and N4 don't.

**F5. How far N6 is from a capsule (I8, D36).** `ModelCert σ cols m` speaks of the columns the log lists (`b.log.cols`), through `N.L.decode`. The exact store's columns (`E.cols`, the interned IDs) can be more: for `positive`, the field `arg 0 x`. The model gives them numbers too, and N6 says nothing about them. That is what a capsule needs to project them away: a valuation that holds and agrees on the public columns. What is missing:
- N6 for entries of the witness stream, not only for one round. It is a direct composition with `searchIStages_witness`.
- A statement in the capsule's own column order.
- The empty log, where `m = []` and nothing needs certifying.

**F6. The run theorem needs `LawfulBProbe` of the lifted type.** The connection emits `LawfulProbe` by transport (`lawfulProbeOf`) but not `LawfulBProbe`, so `JDerivation.mono` doesn't apply to a lifted type out of the box. `instLawfulBProbeN` in `RunGenerated.lean` is five lines by transport through `N.L.toRef_mono`. **Proposal:** a generic `Transport.lawfulBProbeOf` and an emitted instance.

**F7. Atom programs are typed by hand, again (REPORT-P1 F10).** `cleap_typed` stops at `(Bool.L.ofRef (linAtom …)).toRef`. `z7_typed` closes it with `Bool.L.toRef_ofRef` and `linAtom_typed`, otherwise following the walker's steps. **Proposal:** add a lemma `(ofRef (linAtom s rel ops k)).toRef` typed when the operands are, to the walker's list.

**F8. An unbuilt store is rarely reached in search (Z3, I9).** In `searchP` an atom on a pair-typed column never reaches the leaf label. Its post is refused by `refsOK` (`wrongType`), with a reason. The label `unresolved` for an unbuilt store (`leafLabel_unbuilt`) needs a branch whose logged columns pass `refsOK` while `exactOK` fails, for example an interned entry outside the Peano part. I did not prove whether a valid branch can be such a branch.
- `z3_label` pins the label on `positive`'s map under a pair-typed context, which is outside search.
- The brief's "unresolved with its refusal reason" mixes the two cases. The refusal has a reason; the unresolved label has none.
- **Proposal:** prove `Valid → exactStore ≠ none`, or give an unresolved label a reason.

**F9. The node budget must grow with the stage, not only credit (L19).** In `z_stages`, at stage 2 the growing sibling takes all four nodes before the shallow leaf is reached, unlike `sib`, whose sibling is one cut. The reference schedule grows nodes as `2 ^ j`, which `width A d` needs.

**F10. The solver belongs to the schedule, as a function of the index.** `ISchedule` has `stage : Nat → PStage` and `solver : Nat → List Atom → Verdict`. `PStage` stays a solver-free record with `DecidableEq`, so `perRound` stays comparable by evaluation. A solver taking its stage as an argument would put configuration into every call site and give the constant case no simple form.

**F11. The run's stage is far later than the first witness (L24).** In Z1, Z6 and Z7 the first witness is at stage 5. The stage `J` of N3 comes from `pow_dominates` and is much larger. It is an existence in `Prop`, as I6 says; no client computes it.

## 3. Proposals for `doc/DESIGN.md` (not edited)

1. **D40**: rounds are indexed; the schedule's solver is a function of the index; the fixed solver is the constant case (N1). Record F2 as the reason a fixed reference solver cannot serve a run.
2. **L19**: the run milestone is proved for a derivation (N3–N5). What remains is Q26 (from a source answer to a derivation) and discharging the branching bound for generated code (F3).
3. **Q20**: the bound is common to the refinements. Propose a generated arity invariant, and later the depth-`d` weakening (F3).
4. **D36**: add `ModelCert` and N6 beside presence. A capsule needs N6 over the stream and in its column order (F5).
5. **I3**: tag witness entries with the index; keep the fuel for presence (F1).
6. **Generator**: emit `LawfulBProbe` for lifted types (F6); add the atom typing lemma to the walker (F7).
7. **I9 / D12**: decide whether an unbuilt store is reachable from a valid branch, or give unresolved labels a reason (F8).
