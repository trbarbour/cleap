import Cleap.Meta.PairEnvEmit
import Cleap.Bridge.PairEnvGuardTests
import Cleap.Bridge.PairSourceNest
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.PairEnvGenTests: the generated source theorem of a pair query (steps V9.3–V9.5)

doc/TASK-V9.md L6, L7, M1–M6. `#logic_pair_source q` (`Cleap.Meta.PairEnvEmit`) emits and
registers `q.source`, one application of `SourceLevel.env_rule` or `SourceLevel.env_guard_rule`.

* **L6**: `nestQ` (step P7's `(x, (x, y))`) and `shareQ` (`let x := free; (x, let z := free; z)`,
  one shared unknown and one private), generated; the statement is the hand proofs' (`l6_same`).
* **L7**: `guardQ` (`x =:= 0 &> (x, y)`, L2's query), generated; the statement is L2's (`l7_same`).
* **M1**: a pair below a choice (`choiceQ`, typed since the owner's `TypedShape` instance, and still
  refused by shape), a pair whose field recurs (`recQ`), a pair cut at fuel 0
  (`PairOutside.cutP`, by the shape check alone): each refused, naming the shape.
* **M2**: each report says which extension each field and the guard take.
* **M3**: `failQ`, `let z := failed; (0, 1)`: generated; the binding is realised by `⊥`, not
  demanded.
* **M4**: the evidence of each generated theorem (its record) is the theorem, the encodings and the
  generated typing; no hand lemma about the query. Axioms pinned.
* **M5**: each registration accepted as `source`, by `#logic_pair_source`; the record shows the
  typed route (no conservation asked).
* **M6**: this module and `Cleap.Bridge.PairEnvGuardTests` are imported by the audit job
  (`Cleap.Bridge.AuditAll`), whose `#audit_generated` visits their generated names (`lake exe coverage`).
-/

namespace Cleap.Bridge.PairEnvGenTests

open KicsLean
open Cleap.Tests (N)

/-- L6's second query: one shared unknown, one private. -/
@[logic] def shareQ : Bit × Bit :=
  let x : Bit := free
  (x, let z : Bit := free; z)

/-- M3: a pair of constants under a failing, unused binding. -/
@[logic] def failQ : Bit × Bit :=
  let _z : N := failed
  (Bit.zero, Bit.one)

/-- M1: a pair below a choice. -/
@[logic] def choiceQ : Bit × Bit := (Bit.zero, Bit.zero) <|> (Bit.one, Bit.one)

/-- M1: a pair with a recursive field. -/
@[logic] def recQ : N × N :=
  let x : N := free
  let y : N := free
  (x, Cleap.Tests.Constraints.add x y)

/-! ## L6, M2, M5 -/

/--
info: Cleap.Bridge.PairSourceNest.nestQ.source: one application of `Cleap.Bridge.PairEnv.SourceLevel.env_rule`; realisation: binding 1: free, the hole on [0], binding 2: free, the hole on [1]; shared roots [[0],
 [1]]
field 1: no private root: keeps the realisation (extSame)
field 2: no private root: keeps the realisation (extSame)
merge: Cleap.Bridge.PairEnv.merge_same; rules: hbs_of ×1, hbc_of ×1, var ×3, pair ×1
registered as `source`
-/
#guard_msgs in
#logic_pair_source Cleap.Bridge.PairSourceNest.nestQ

/--
info: Cleap.Bridge.PairEnvGenTests.shareQ.source: one application of `Cleap.Bridge.PairEnv.SourceLevel.env_rule`; realisation: binding 1: free, the hole on [0]; shared roots [[0]]
field 1: no private root: keeps the realisation (extSame), stated as extAgree for the merge
field 2: private root [1]: extends the realisation outside the shared roots (extAgree)
merge: Cleap.Bridge.PairFrame.MergeOn.of_reads; rules: hbs_of ×1, hbc_of ×1, var ×2, priv ×1
registered as `source`
-/
#guard_msgs in
#logic_pair_source shareQ

/-- **L6.** The generated theorem has the hand proofs' statement (step P7's `nestQ_source`, step
P9's `nestQ_source_env`): equal by proof irrelevance only if the statements are one. -/
theorem l6_same : Cleap.Bridge.PairSourceNest.nestQ.source = Cleap.Bridge.PairSourceNest.nestQ_source ∧
    Cleap.Bridge.PairSourceNest.nestQ.source = Cleap.Bridge.PairEnvTests.nestQ_source_env :=
  ⟨rfl, rfl⟩

/-- **L6.** `shareQ` answers every pair: the private unknown is independent of `x`. -/
theorem shareQ_answers (u v : Bit) : answers shareQ.ctx shareQ.L (u, v) := by
  refine (shareQ.source (u, v)).mp ⟨Faithful.total (u, v), ?_⟩
  exact Cleap.Source.Derives.let_iff.mpr ⟨Faithful.enc u, .free, Cleap.Source.Derives.pair_pair_iff.mpr
    ⟨.var (Cleap.Source.Le.refl _), Cleap.Source.Derives.let_iff.mpr ⟨Faithful.enc v, .free,
      .var (Cleap.Source.Le.refl _)⟩⟩⟩

/-! ## M3 -/

/--
info: Cleap.Bridge.PairEnvGenTests.failQ.source: one application of `Cleap.Bridge.PairEnv.SourceLevel.env_rule`; realisation: binding 1: failed, ⊥ (not demanded); shared roots []
field 1: no private root: keeps the realisation (extSame)
field 2: no private root: keeps the realisation (extSame)
merge: Cleap.Bridge.PairEnv.merge_same; rules: hbs_of ×1, hbc_of ×1, const ×2
registered as `source`
-/
#guard_msgs in
#logic_pair_source failQ

/-! ## L7 -/

/--
info: Cleap.Bridge.PairEnvGuardTests.guardQ.source: one application of `Cleap.Bridge.PairEnvGuard.SourceLevel.env_guard_rule`; realisation: binding 1: free, the hole on [0], binding 2: free, the hole on [1]; shared roots [[0],
 [1]]
field 1: no private root: keeps the realisation (extSame), stated as extAgree for the merge
field 2: no private root: keeps the realisation (extSame), stated as extAgree for the merge
guard: rule guard (Cleap.Bridge.PairEnvKit.const_n_zero), the constraint's own ID [2] is its private root; keeps the realisation (extSame), stated as extAgree for the merge
merge: Cleap.Bridge.PairEnvGuard.MergeExt3.of_reads; rules: hbs_of ×1, hbc_of ×1, guard ×1, var ×2
registered as `source`
-/
#guard_msgs in
#logic_pair_source Cleap.Bridge.PairEnvGuardTests.guardQ

/-- **L7.** The generated theorem has L2's statement. -/
theorem l7_same : Cleap.Bridge.PairEnvGuardTests.guardQ.source =
    Cleap.Bridge.PairEnvGuardTests.guardQ_source := rfl

/-! ## M1 -/

/--
error: #logic_pair_source: a pair below a choice (the program chooses before the pair)
-/
#guard_msgs in
#logic_pair_source choiceQ

/--
error: #logic_pair_source: a pair with a recursive field: field [2] changes with fuel (fuel 0 and fuel 1 differ)
-/
#guard_msgs in
#logic_pair_source recQ

/--
error: #logic_pair_source: a pair cut by fuel: the program is `cut` at fuel 0 and a pair from fuel 1
-/
#guard_msgs in
#logic_pair_shape Cleap.Bridge.PairOutside.cutP

/--
error: #logic_pair_source: a pair below a choice (the program chooses before the pair)
-/
#guard_msgs in
#logic_pair_shape Cleap.Bridge.PairOutside.c4P

-- M1: the pair below a choice is typed (the owner's `TypedShape`), so its refusal is the shape's.
/--
info: choiceQ: typed: choiceQ.typed; not conserving: pair result: typed source correspondence is available directly (`SourceLevel` against typed answers); the conversion from raw answers lacks conservation (no `Conserves` instance for a pair)
-/
#guard_msgs in
#logic_typing choiceQ

/-! ## M4, M5: the records -/

/--
info: Cleap.Bridge.PairSourceNest.nestQ: program Cleap.Bridge.PairSourceNest.nestQ.L; typing context: generated (Cleap.Bridge.PairSourceNest.nestQ.ctx)
  relation proved: binding (source)
  classification (the reader's, of the query): binding
  source: Cleap.Bridge.PairSourceNest.nestQ.source; declaration: generated by `#logic_pair_source`; registration: by `#logic_pair_source`; evidence: [Cleap.Bridge.PairSourceNest.nestQ.source, Cleap.Bridge.instFaithfulProd, Cleap.Std.N, Prod, Cleap.Source.Ty.nat, Cleap.Source.Ty.pair, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.PairSourceNest.nestQ.typed]; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record Cleap.Bridge.PairSourceNest.nestQ

/--
info: Cleap.Bridge.PairEnvGenTests.shareQ: program Cleap.Bridge.PairEnvGenTests.shareQ.L; typing context: generated (Cleap.Bridge.PairEnvGenTests.shareQ.ctx)
  relation proved: binding (source)
  classification (the reader's, of the query): binding
  source: Cleap.Bridge.PairEnvGenTests.shareQ.source; declaration: generated by `#logic_pair_source`; registration: by `#logic_pair_source`; evidence: [Cleap.Bridge.PairEnvGenTests.shareQ.source, Cleap.Bridge.instFaithfulProd, Cleap.Bridge.Bit, Cleap.Source.Ty.bit, Cleap.Bridge.instFaithfulBitBit, Cleap.Bridge.PairEnvGenTests.shareQ.typed]; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record shareQ

/--
info: Cleap.Bridge.PairEnvGenTests.failQ: program Cleap.Bridge.PairEnvGenTests.failQ.L; typing context: generated (Cleap.Bridge.PairEnvGenTests.failQ.ctx)
  relation proved: binding (source)
  classification (the reader's, of the query): binding
  source: Cleap.Bridge.PairEnvGenTests.failQ.source; declaration: generated by `#logic_pair_source`; registration: by `#logic_pair_source`; evidence: [Cleap.Bridge.PairEnvGenTests.failQ.source, Cleap.Bridge.instFaithfulProd, Cleap.Bridge.Bit, Cleap.Source.Ty.bit, Cleap.Bridge.instFaithfulBitBit, Cleap.Bridge.PairEnvGenTests.failQ.typed]; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record failQ

/--
info: Cleap.Bridge.PairEnvGuardTests.guardQ: program Cleap.Bridge.PairEnvGuardTests.guardQ.L; typing context: generated (Cleap.Bridge.PairEnvGuardTests.guardQ.ctx)
  relation proved: binding (source)
  classification (the reader's, of the query): binding
  source: Cleap.Bridge.PairEnvGuardTests.guardQ.source; declaration: generated by `#logic_pair_source`; registration: by `#logic_pair_source`; evidence: [Cleap.Bridge.PairEnvGuardTests.guardQ.source, Cleap.Bridge.instFaithfulProd, Cleap.Std.N, Cleap.Source.Ty.nat, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.PairEnvGuardTests.guardQ.typed]; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record Cleap.Bridge.PairEnvGuardTests.guardQ

end Cleap.Bridge.PairEnvGenTests

/-! ## Axioms (pinned; M4) -/

/-- info: 'Cleap.Bridge.PairSourceNest.nestQ.source' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairSourceNest.nestQ.source
/-- info: 'Cleap.Bridge.PairEnvGenTests.shareQ.source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvGenTests.shareQ.source
/-- info: 'Cleap.Bridge.PairEnvGenTests.failQ.source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvGenTests.failQ.source
/-- info: 'Cleap.Bridge.PairEnvGuardTests.guardQ.source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvGuardTests.guardQ.source
/-- info: 'Cleap.Std.ProdInst.instTypedShape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdInst.instTypedShape
