# Report: step B1 (the capability record: origin, evidence, reading, refusal reasons)

17 December 2026 · brief: `doc/TASK-B1.md` · design: `doc/DESIGN.md` D12, D29, D32, D39, L15, L16, L20, L22 · code: `Cleap/Meta/Audit.lean`, `Ext.lean`, `Lift.lean`, `Capability.lean`, `Cleap/Bridge/Extract.lean`, `Statement.lean`, `Cleap/Meta/Connect.lean`, `KicsLean/Answers.lean`, `AtomGuard.lean`, `SortedAnswers.lean`, `BranchSearch.lean`, `BranchPrune.lean` · tests: `Cleap/Tests/AuditCycle.lean`, `Cleap/Bridge/CapabilityRecordTests.lean`, `Cleap/Tests/CapabilityRecordChecked.lean`, `Cleap/Bridge/ReadingTests.lean`, `Cleap/Tests/Branch.lean` · trace: `doc/TRACE.md` §45

**Status: complete.** B1.0 and B1.1 in PR 98; B1.2, B1.3 and B1.4a in PR 102; B1.4b (the reading) in PR 107; B1.5 (refusal reasons) and this report in the next PR. Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned. The nine registered results keep their status (seven `source`, two `sourceRaw`), and all nine read `binding`.

> **A capability now says where its context came from, what it rests on, and which semantics it is about.** The lifter records whether it generated a query's typing context (or why it declined), and `source` is refused without a generated one. The evidence of a registered result is a list (the pairing theorem, `q.typed`, the conservation theorem on the raw route, the `Faithful` instance, the reader's `CheckedOp` instances), and the profile is over all of it. A query whose program can post an atom reads jointly: its `source` is `SourceLevelA`, and a binding statement for it is refused. A refused key carries its reason.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| A1 (the brief's example, both orders) | Done: all six walks report `[bad]`; the paths are pinned | `Cleap/Tests/AuditCycle.lean` |
| Q1 | Done: a CI check over every constant of a generated group with a cycle (268 constants): the shared memo equals fresh walks in both orders | `#audit_cycles` (`Cleap/Tests/Audit.lean`), `cycleMismatches` |
| B1.1 (R8) | Done: `axiomsWalk` returns the walk's axioms and the in-progress nodes it read; a result is cached only when it read no placeholder but its own | `AxiomMemo`, `axiomsWalk` |
| O1 | Done: a forged `lamQ2.ctx` and an `axiom lamQ2.typed` are refused, and the message names the generator's reason ("a logic variable inside a lambda") | `CapabilityRecordTests` O1, `OpenPaired` `lamQ` pin |
| O2 | Done: a hand-written `e5o.typed` of the fixed type, for a query with a generated context, is accepted and listed as evidence | `e5o.typed`, `e5o_source`, `#logic_record e5o` |
| E1 | Done: a `source` whose pairing is axiom-free and whose `q.typed` uses `Classical.choice` has a classical profile; the pairing alone does not | `e5c`, `#axiom_profile e5c_source`, `#logic_record e5c` |
| E2 | Done: a real registration of `afbF`'s `sourceRaw` stores the `CheckedOp` instance the reader chose (`subQ_monus`) in its evidence | `afbF_sourceRaw`, `#logic_record afbF` (`Cleap/Tests/CapabilityRecordChecked.lean`) |
| E3 (Astra, `doc/REVIEW-97-104.md` §1) | Done: the whole `Faithful` instance is evidence, arguments included. A constructive builder `mkFaithful` applied to a helper instance proved with `Classical.choice` makes both registered profiles classical, while the pairing at `enc` is `propext + Quot.sound` | `e5f_source`, `e5f_sourceRaw`, `#axiom_profile e5f_pairing`, `#logic_record e5f` |
| One read (Astra §1) | Done: the statement's term and the reader's instances come from one read; with no reader loaded, or a failed read, registration is refused with the cause, and no profile is issued | `sourceReaderHook`, `readSource`, `statementOf`; `lamQ2_raw` (refused by the reader); `e5o` is the control whose read chose no instance |
| Q2 | Done: `answersA` is `answersWith JointSem.semA` (`Iff.rfl`); `JointSem` has no search classes; `LawfulJoint` proves the executable `BranchTerm.semA` equal, with instances for numbers, Booleans and every connected type | `answersA_iff_with`, `JointSem`, `LawfulJoint`, `Transport.lawfulJoint` |
| Q3 | Done: an atom-free program gives the same answers under both readings | `answers_iff_answersA_of`, `answers_iff_answersA_of_noAtom`, `SourceLevel.iff_joint`, `e5o_joint` |
| G1 | Done: `gq` (a demanded false atom over a free number) has a true binding statement (`gq_binding`; both sides empty), and its registration as `source` is refused; `sourceRaw` too | `Cleap/Bridge/ReadingTests.lean` |
| G2 | Done: the joint pairing (`gq_joint`, through `paired_ofF`) is accepted; `#logic_record` and `#logic_capabilities` show `reading: joint (gq.L posts an atom)` | same |
| G3 | Done: the nine registered results and the capability fixtures read `binding`; only the new report line moved in their pins | `Cleap/Tests/Capability.lean`, `CapabilityFixtures.lean` |
| Q4 | Done: one reason per refusal occurrence, from three that are exclusive by a fixed priority (F10), each characterised; each entry of a round's `refused` is a visited node's key with the one reason decided at that node; entries are never merged by key | `refusalOf_clash_iff`, `refusalOf_deadField_iff`, `refusalOf_wrongType_iff`, `bbfs_refused_reason`, `searchB_refused_reason`, `pvisit_refused_reason`; `refused_twice` (one key, two branches, two reasons), `refused_both` (one atom, a dead field and a Boolean) |
| F1 | Done: `b3_other` clash, `b10_dead` dead field, `b10_pair` and an atom over a Boolean ID (`f1_bool`) wrong type; the same in the surface rows `dead_row`, `two_row_badType` | `Cleap/Tests/Branch.lean`, `Cleap/Tests/AtomSurface.lean` |

**G1 before the switch.** The brief asks that G1 be pinned as accepted before the change. The B1.4b tests were written after the switch, so this was shown by building `ReadingTests.lean` against the PR 102 tree (no reading yet): `gq_binding_reg` registered as `source`, `gq_raw_reg` as `sourceRaw`, both with `propext + Quot.sound`, and the capability report listed both. The build output is kept beside the B1 work notes; it is not a pinned test.

## 2. Design findings

**F1. D29: no pin moved under R8, and the past reports stand.** With the walk fixed, every axiom pin in the repository and every `#audit_report` stayed the same. The new CI check (Q1) compares the memo with fresh walks over all 268 constants in generated inductive groups, so a future under-report of this kind fails the build. This shows no change in the checked inventory; it can't establish that every historical report was right (Astra, `doc/REVIEW-97-104.md` §3). The cycle in the brief needs an index type that mentions a constant the constructor's type does not, and no generated type has that shape yet.

**F2. D32: some axiom pins went down, none up.** Making `answersA` an instance of `answersWith` at a class-free `semA` removed `Quot.sound` from results that reached `semA` through the proof fields of `BranchTerm`: `N.L/Bool.L.answers_iff_answersA`, `PairSound.answersA_sound`, `Tests.SortedAnswers.t6`, `paired_of`, `paired_ofF`, `letChoiceM_unpaired`, `answersA_soundT`, `paired_ofFT`, `mixQM_unpaired` (each `[propext, Quot.sound]` → `[propext]`) and `rep1M_unpaired` (→ none). The old reports over-stated these profiles: the profile of a statement followed the instance it was stated through, not its meaning. Audit counts rose by 2 per connected type (`instJointSem`, `instLawfulJoint`).

**F3. R1: the record is the lifter's entries plus one registration entry.** The lifter writes the context's origin (`ctxOriginExt`: generated, or declined with the reason) and the reading (`readingExt`). Registration writes one entry (`registrationExt`): the fixed statement the theorem was checked against and its evidence, both built from one read of the query. `#logic_record q` shows the program, the origin, the reading and, per capability, the theorem, the evidence and the profile; a registration without its entry shows as incomplete, with no profile.

Two earlier versions were wrong, and the way they were wrong is worth recording. The first stored the reader's instances from `source%`: a `source%` inside a theorem body runs in an asynchronous context, where the environment write panics and is lost, and the evidence depended on where `source%` was used first. The second read the term twice, once for the statement and once for the evidence, through a hook whose default, and whose failure, was an empty list: a missing reader looked like a reading that chose no instance, which makes a profile look *more* constructive (Astra, §1). Now the statement and the evidence come from the same read, and a failed read refuses.

**F3a. The encoding is evidence as a whole term.** The pairing proves agreement at an encoding; registration also attests that the encoding satisfies the `Faithful` laws, and that can rest on more than the pairing does. Recording only the head constant of the synthesized instance missed a witness passed to an instance builder (E3), as Codex had found for `CheckedOp` instances. Both are now walked whole, and an instance left with an unassigned variable is refused.

**F4. R3 left out.** A hand context would need a statement that it is *the* context of the program. The generated one is defined by the lifter's walk; there is no independent specification to prove a hand context against, short of a reconstruction function in Lean, which is the generator itself. The weaker property (the program is typed under the hand context) is what `q.typed` already proves and is not enough: under a wider context more valuations are well typed. **Proposal:** keep the route closed. A query without a generated context has `sourceRaw`, which is honest about what it claims. *Amended in step B2 (doc/TASK-B2.md, B2.1; Astra's REVIEW-107-116 §5):* the fallback is for **binding** queries only. A joint query has no raw fallback, since `sourceRaw` cuts at atoms and a cut is not a failure; its refusal names the missing evidence and says so.

**F5. O1 before the change.** A forged `lamQ2.ctx` and an axiom `lamQ2.typed` passed the context and typing checks; registration then failed only because the reader refuses lambdas. A query that the reader can read would have been accepted with a forged context.

**F6. R5: the reading belongs to the query.** The brief asks whether the reading should be a property of the query or of each capability. It is a property of the program the lifter emits: whether `linAtom` can be reached, directly or through a lifted callee. Two capabilities of one query can't sensibly disagree: `iterates`, `good` and `exact` are about the program, not a reading of it, and `paired` names its own statement. A missing entry for a callee counts as joint, so an unrecorded callee can't make a query look atom-free. **Proposal:** D32 states the reading as a field of the query's record.

**F7. A binding `source` for an atom query was registrable, and only by vacuity.** Before the switch, G1's binding statement was accepted. With a true atom the binding statement is false (the cut hides the answer), so the only wrongly registrable case is the empty one. No registered result was affected (G3).

**F8. `cleap_typed` can't type atom programs.** `twoGuards`, `t6` and `gq` are reported "not typed: no congruence lemma": the tactic has no rule for `linAtom` (`linAtom_typed` exists and is used by hand in `gq.typed`). A one-line addition to the walk's lemma table; left to P1, which edits the typing modules.

**F9. R9: which refusal reasons a client can act on.**

- **Dead field**: the program reads a field of a value the branch has decided to a constructor without that field. It is a bug in the query, or a guard that should sit inside the match; the client can fix it, and no amount of budget will help.
- **Wrong type**: an atom over a non-number. Either the program or the context is wrong (`f1_bool` is a context that types the root as a Boolean). Like a dead field, it is a static error, and the typed surface (`atom!` over `N`) can't produce it. **Proposal:** a generated query should never see it; the generator could check it once per guard.
- **Clash**: one key, two payloads. In generated code keys are supply IDs, so a clash means two guards share a key: a lifter bug, not a user error. The client can only report it.

All three make a round non-exhaustive, so an empty result with a refusal is never "no answers". A key refused at two nodes appears twice, each time with that node's reason; the reason is per node, and `refusalOf` is a function, so a node has exactly one.

**F10. The refusal reason needed one more choice.** A post can fail both ways at once (one reference out of scope, another of the wrong type), so the causes are not logically exclusive (Astra, §2). `refusalOf` gives one diagnostic per refusal occurrence, with a fixed priority: a dead field when any reference is out of scope, a wrong type only when all are in scope. Q4's characterisations state this order; `refused_both` pins it. A key refused on two paths gives two entries, each with its own reason (`refused_twice`). None of the three warrants retrying with more credit.

## 3. Proposals for `doc/DESIGN.md`

1. **D32:** the record is the lifter's entries plus one registration entry (statement and evidence from one read); list its parts as in F3, with the reading as a field of the query (F6), and the encoding's whole instance as evidence (F3a).
2. **D32 / D39:** close R3 (F4).
3. **D29:** state the invariant the audit keeps (cache only results that read no placeholder but their own) and the CI comparison (Q1).
4. **D12:** the three reasons and their precedence (F10); clash is reported as an internal error for generated programs (F9).

## 4. Pins that moved

- Axiom pins: only down, the list in F2.
- Audit counts: +2 per connected type (`SumTo`, `AxiomsOpen`, `Tests/SortedAnswers`, `Bridge/Axioms`, `Tests/Audit`, `AtomPairedGen`).
- Capability reports: one new line, `reading: binding`, in every `#logic_capabilities` pin, and `; reading: binding` in the `#logic_record` pins.
- `OpenPaired`'s `lamQ` refusal: the message now names the generator's reason.
- Search results: `refused` holds `Refusal` (key and reason) in `BResult`, `BSearchResult`, `PResult` and `PSearchResult`; the views in `Tests/Branch`, `Prune`, `Rounds` and `AtomSurface` changed type, and the four rows with a refusal gained their reasons.
