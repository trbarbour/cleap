# Report: step B8 (the claims command consumes a registered joint source theorem)

19 December 2026 · brief: `doc/TASK-B8.md` (amended by PR 204) · design: `doc/DESIGN.md` D41, Q26 · code: `Cleap/Meta/PairGen.lean` (`jointSource?`, the joint route of `#logic_derive_claims`), `Cleap/Meta/Capability.lean` (`sourceLevelADiff`, `sourceDiffLine`; the coverage record's guarantee) · tests: `Cleap/Bridge/B8Client.lean`, `B8Refusals.lean`, `B8Bypass.lean`, `B8Diamond.lean` (new), `Cleap/Bridge/P11Query.lean` (claims now references), re-pins (F7) · trace: `doc/TRACE.md` §98 · review during the step: Fable (ruling 1, /mnt/project-files/b8/fable-ruling.md)

**Status: complete (B8.0 to B8.4).**

> **The milestone query's claims are now emitted by the command.** A client that registers only the hand proof `qa_sourceA` as `qa`'s `source` gets `qa.certified`, `qa.sound`, `qa.covered` and `qa.correct` from `#logic_derive_claims qa`, with the statements of step P11's hand declarations and without using them. The command finds the theorem by capability, not by name, and checks it by rebuilding the statement the query fixes.

No claim statement changed. Nothing renamed. `doc/DESIGN.md` not edited.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| H1 (B8.0) | Done. What the interface resolves for `qa` with nothing registered, pinned (`#logic_claims qa`); the pre-B8 behaviour of the command is F1 | `B8Refusals.lean` |
| C1, C2 (B8.1) | Done. `jointSource? q` reads the active registration of `source`; a `SourceLevelA` theorem there is compared with the statement rebuilt by `statementOf .source q P`, by definitional equality; a mismatch refuses before anything is added, naming every component that differs. A binding `source` is not this route | `PairGen.lean` |
| C3 | Done. With a joint theorem the route is used and the command's report says so ("route: …"), noting unused scalar capabilities; the joint route emits no `natOnly` (a pair root owes none). The scalar routes are unchanged (T7: every scalar pin, e.g. `E5Registration`, `B6Tests`, `B7Base`, passes unchanged apart from F7's added wording) | `B8Client.lean` (`recorded 4`, no `natOnly`) |
| C4 | Done. `q.sound`, and at the stated schedule `q.covered`, `q.correct` (at another schedule `q.covered_at.<full name>`, `q.correct_at.<full name>`), as the scalar routes name them; certification by `Certified.of_good_typed` | `B8Client.lean` |
| C5, H3, T2 | Done. A second request at the default schedule reuses everything ("reused … still registered") and adds nothing; at `Cleap.Bridge.B7FastA.fast` it adds that schedule's coverage and correctness and leaves the default's alone | `B8Client.lean` |
| C7 | Done. The command's line for derived coverage names the schedule, its closer and the two schedule facts, and says that coverage gives a witnessed label and a representing valuation, not a displayed model; every coverage record now says the same (F7) | `B8Client.lean`; `Capability.lean` |
| H2 (B8.2) | Done. `type_of%` of each emitted claim is `rfl`-equal to P11's hand declaration's | `B8Client.lean` |
| H5 | Done. The constants each emitted claim reaches (followed through `Cleap.Bridge.P11Query`) include none of P11's hand claims; coverage reaches `qa_sourceA` | `B8Client.lean` (`reachIn`, `handReached`) |
| H4 | Done. Every emitted declaration: `propext`, `Quot.sound` | `B8Client.lean` |
| T1 | Done. The client registers `qa_sourceA` and writes no claim declaration | `B8Client.lean` |
| T3 | Done. At a schedule with resource growth only, coverage and correctness are absent and the missing fact (`LeafProgress`) is named; certification and soundness are there | `B8Client.lean` (`resOnly`) |
| T4 | Done, at two layers. At the attribute: five theorems, one per component, each refused with that component named, no slot written. At the command, through a registry write that bypasses the attribute (test only): the same five, each refused with no declaration added | `B8Refusals.lean`, `B8Bypass.lean` |
| T5 | Done. Two live registrations of `qa`'s `source`: refusal naming both, nothing added | `B8Bypass.lean` |
| T6 | Done. `qa_sourceA` registered as `i2`'s or `i3`'s `source` is refused (the reading and the program differ, and for `i3` the context): the mutants are refused at the claim that refused them before | `B8Refusals.lean` |
| T7 | Done (C3) | build |
| Acceptance 1 | Done. `P11Query.lean` keeps `qa_certified`, `qa_sound`, `qa_covered` only as references for H2, marked, registered nowhere; P11's record pin (I7) moved to the client, where every claim is now generated | `P11Query.lean`, `B8Client.lean` |
| Acceptance 2 (B8.4) | Done. The first request runs under E5's `#registration_check`: four declarations, all recorded. The failing form, shown once (F6) | `B8Client.lean` |
| Acceptance 3 | `lake exe coverage`, `lake exe inventory` pass; `AuditAll` re-pinned | CI |

## 2. Design findings

**F1. What the command resolved before (B8.0).** `elabLogicDeriveClaims` asked for `q.snd` (soundness) and `q.cmpF` with `q.natOnly` (coverage) by name. For `qa`, with `qa_sourceA` registered, it emitted `qa.certified` only; soundness was "absent (no `qa.snd`)" and coverage "absent (missing `qa.cmpF`; the completeness half is refused: …)". That is why P11 wrote three one-line declarations by hand.

**F2. C2's five checks: registration already enforces them; the command's check still matters.** The attribute rebuilds the fixed statement and compares it whole (`registerCapability`), so a theorem with another context, reading, encoding, program or instances never enters the slot. The command re-checks for two reasons: an entry may arrive without passing that module's check (imports; the bypass tests), and **the statement can change after registration**. The context and reading are fixed by the declaring module, but the encoding and the joint semantics are chosen by instance resolution where the statement is rebuilt. `B8Diamond` adds a local `Faithful (N × N) _` instance of higher priority, lawful and equal to the registered encoding as a function but not definitionally (its `enc` is an irreducible copy of `encProd`): the client's registration is no longer the statement there, and the command refuses, naming the encoding. So the divergence Fable asked about is reachable, through instances only. It needs no `replaces`-style rule: refusing is right, and re-registering in that module is the remedy. (A first attempt, wrapping the whole instance in an irreducible definition, was refused earlier, by the constructor check G2: "has no list of field reads".) A design note for D41: "fixed statement" means fixed at the point of use, including instance selection.

**F3. Are the five independent?** Not quite. *Program and instances* are linked: the joint semantics is synthesised from the program's type, so a theorem about another program usually differs in the instances too, and an instance mismatch with the same program needs a hand-stated theorem with an explicit instance (`src_inst`). *Context and program* are linked for generated queries: for M6 the context compares equal to `qa`'s (both have one pair root), so its refusal names only the reading and the program. *Reading* and *encoding* are independent of each other and of the rest. All five stay as diagnostics; the decision is one comparison.

**F4. Keyed by kind is enough.** The registry stores the theorem's name under `q ++ source`. No second copy of the statement is stored or needed: the statement is rebuilt from the query at every use, which is also what makes F2's instance change visible.

**F5. The mismatch fixtures are conservative.** Four of the five mismatching theorems wrap the real component in an `@[irreducible]` definition and are proved from `qa_sourceA` by unfolding everything. They are true; the refusal shows that the statement is fixed up to reducible unfolding, not up to kernel or propositional equality. Structure eta does not see through the wrapped instance (the refusal names "the instances" and nothing else).

**F6. The failing form of the registration fixture.** Run once in a scratch module, not kept: the route's request followed by one declaration that no generator records gives `registration: the command Cleap.Meta.PairGen.elabLogicDeriveClaims emitted 1 declaration(s) that no recording extension holds and no clause accounts for: [… qa.stray …] (J1 of doc/TASK-E5.md); recorded 4, …, remainder 1`. The kept fixture records 4 with remainder 0.

**F7. Changed pins.** Every coverage record and summary gains "it gives a witnessed label and a representing valuation, not a displayed model" (C7): 34 pinned lines in 11 test modules. `P11Query`'s record pin moved to `B8Client`. The audit's global pin and the boundary counts change with the new generated claims (the audit gains 6 proofs: 7440 to 7446 on the base it was written on). The command's elaborator needed `maxHeartbeats 400000` (one long `do` block; the joint check was moved into `jointSource?` to keep it smaller).

**F8. Nothing in the join depends on a name now.** `Correct.of_claims` is applied to the three claims the same request has just checked or reused. The joint route reads the slot, not a name. What remains name-based is the naming of the emitted claims (C4), by design.

**F9. Two fixes from review (Codex, PR 206).** The route recognised a joint theorem by the syntactic head `SourceLevelA` of its type, while registration accepts any definitionally equal type; a theorem stated through a proposition `abbrev` registered but then left soundness and coverage absent. The lookup now looks through reducible wrappers (`whnfR`) and compares and diagnoses the unfolded form (`B8Abbrev`). And `Cleap.Meta.PairGen` now imports `Cleap.Bridge.CoverJoint`, where the coverage theorem the route applies lives; before, a client had to import it separately (the tests did through `P11Query`). The closure pin of `PairRouteClient` grows by that module (137 to 138).

## 3. Proposals (for the next design round; `doc/DESIGN.md` not edited)

1. **D41:** state that a registration's fixed statement is rebuilt at each use, including instance selection, so a local instance can invalidate it in one module (F2); keep the command's re-check.
2. **Registration:** record the selected encoding and semantics instances with a `source` registration, so the refusal of F2 can say which instance changed, not only which component.
3. **Generator:** the claims elaborator is one long `do` block near the heartbeat limit; split it by claim before V11 adds to it.
