import Cleap.Bridge.P11Alias
import Cleap.Bridge.P11Mutants

/-!
# Step B8.3: a joint source theorem that is not the query's is refused at registration (T4, T6)

doc/TASK-B8.md, C2 (amended) and Fable's ruling 1 (/mnt/project-files/b8/fable-ruling.md). The
registration of `source` rebuilds the statement the query fixes and compares it with the theorem's
by definitional equality; a refusal names every component that differs (context, reading,
encoding, program, instances). Five theorems, each the joint source theorem of `qa` changed in one
component; each is refused and no slot is written.

The program mismatch is genuine (M6's theorem). The other four wrap the real component in an
`@[irreducible]` definition and are proved from `qa_sourceA` by unfolding everything: they hold,
but registration fixes the statement only up to reducible unfolding, not up to kernel or
propositional equality, so these refusals are conservative.
-/

namespace Cleap.Bridge.B8Refusals

open KicsLean Cleap.Bridge
open Cleap.Source (Tm Val Ty)
open Cleap.Tests (N)
open Cleap.Bridge.P11Query

/-- `qa`'s context, behind a wall. -/
@[irreducible] def ctxW : TypingCtx := qa.ctx

/-- `qa`'s reading, behind a wall. -/
@[irreducible] def readW : Tm [] (.pair .nat .nat) := source% qa

/-- The registered encoding, behind a wall. -/
@[irreducible] def encW : N × N → Val (.pair .nat .nat) := Faithful.enc

/-- The owner's joint semantics of pairs, behind a wall. -/
@[irreducible] def jointW : JointSem (Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) (N × N) :=
  Cleap.Std.ProdBranch.instJointSem

theorem src_ctx : SourceLevelA ctxW (source% qa) Faithful.enc qa.L := by
  with_unfolding_all exact qa_sourceA

theorem src_read : SourceLevelA qa.ctx readW Faithful.enc qa.L := by
  with_unfolding_all exact qa_sourceA

theorem src_enc : SourceLevelA qa.ctx (source% qa) encW qa.L := by
  with_unfolding_all exact qa_sourceA

theorem src_inst : @SourceLevelA _ _ jointW _ qa.ctx (source% qa) Faithful.enc qa.L := by
  with_unfolding_all exact qa_sourceA

/-! ## B8.0: what the claims interface resolves for `qa` with nothing registered

Inspection only (`#logic_claims` adds nothing). Before step B8, `#logic_derive_claims` asked for
the scalar capabilities `qa.snd`, `qa.cmpF` and `qa.natOnly` by name, so with `qa_sourceA`
registered it still emitted certification only (doc/reports/REPORT-B8.md F1). -/

/--
info: Cleap.Bridge.P11Query.qa:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.P11Query.qa.good, Cleap.Bridge.P11Query.qa.typed), derived; typed certification: the conjunction with typing (`Cleap.Bridge.P11Query.qa.typed`, generated)
  covered: unsupported: no coverage theorem registered at `Cleap.Bridge.defaultSchedule`; the schedule's evidence is registered, so a derivation gives one (`#logic_derive_claims` for a generated query; `Cleap.Bridge.coversObs_of_run` for each observation)
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered: not derived: needs both claims
-/
#guard_msgs in #logic_claims qa

/-! ## T4 at the attribute: five refusals, each naming what differs -/

/--
error: logic: `Cleap.Bridge.B8Refusals.src_ctx` does not state the capability `source` of `Cleap.Bridge.P11Query.qa`: the statement is fixed, with the context `Cleap.Bridge.P11Query.qa.ctx`, the term `source% Cleap.Bridge.P11Query.qa` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected
  SourceLevelA qa.ctx
    (Tm.free.let_
      (((Tm.var Source.Var.here).fst.let_
            (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Tm.var Source.Var.here)))
    Faithful.enc qa.L
A theorem about another term or encoding registers as `paired`; an equivalence with `source% Cleap.Bridge.P11Query.qa` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`).
differs in: the context
the context, in the theorem's type:
  ctxW
and rebuilt here:
  qa.ctx
-/
#guard_msgs in attribute [logic_capability qa source] src_ctx

/--
error: logic: `Cleap.Bridge.B8Refusals.src_read` does not state the capability `source` of `Cleap.Bridge.P11Query.qa`: the statement is fixed, with the context `Cleap.Bridge.P11Query.qa.ctx`, the term `source% Cleap.Bridge.P11Query.qa` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected
  SourceLevelA qa.ctx
    (Tm.free.let_
      (((Tm.var Source.Var.here).fst.let_
            (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Tm.var Source.Var.here)))
    Faithful.enc qa.L
A theorem about another term or encoding registers as `paired`; an equivalence with `source% Cleap.Bridge.P11Query.qa` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`).
differs in: the reading
the reading, in the theorem's type:
  readW
and rebuilt here:
  Tm.free.let_
    (((Tm.var Source.Var.here).fst.let_ (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
      (Tm.var Source.Var.here))
-/
#guard_msgs in attribute [logic_capability qa source] src_read

/--
error: logic: `Cleap.Bridge.B8Refusals.src_enc` does not state the capability `source` of `Cleap.Bridge.P11Query.qa`: the statement is fixed, with the context `Cleap.Bridge.P11Query.qa.ctx`, the term `source% Cleap.Bridge.P11Query.qa` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected
  SourceLevelA qa.ctx
    (Tm.free.let_
      (((Tm.var Source.Var.here).fst.let_
            (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Tm.var Source.Var.here)))
    Faithful.enc qa.L
A theorem about another term or encoding registers as `paired`; an equivalence with `source% Cleap.Bridge.P11Query.qa` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`).
differs in: the encoding
the encoding, in the theorem's type:
  encW
and rebuilt here:
  Faithful.enc
Two encodings or instances that agree as functions are still different statements: a transport theorem from the checked statement to this one is the way across; nothing is transported automatically (H7 of doc/TASK-E8.md).
-/
#guard_msgs in attribute [logic_capability qa source] src_enc

/--
error: logic: `Cleap.Bridge.P11Alias.m6_sourceA` does not state the capability `source` of `Cleap.Bridge.P11Query.qa`: the statement is fixed, with the context `Cleap.Bridge.P11Query.qa.ctx`, the term `source% Cleap.Bridge.P11Query.qa` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected
  SourceLevelA qa.ctx
    (Tm.free.let_
      (((Tm.var Source.Var.here).fst.let_
            (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Tm.var Source.Var.here)))
    Faithful.enc qa.L
A theorem about another term or encoding registers as `paired`; an equivalence with `source% Cleap.Bridge.P11Query.qa` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`).
differs in: the reading, the program
the reading, in the theorem's type:
  Tm.free.let_
    ((Tm.var Source.Var.here).let_
      (((Tm.var Source.Var.here).fst.let_
            (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (((Tm.var Source.Var.here).fst.eq (Tm.var Source.Var.here).snd).guard
          ((Tm.var Source.Var.here).fst.pair (Tm.var Source.Var.here).snd))))
and rebuilt here:
  Tm.free.let_
    (((Tm.var Source.Var.here).fst.let_ (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
      (Tm.var Source.Var.here))
the program, in the theorem's type:
  P11Alias.m6.L
and rebuilt here:
  qa.L
-/
#guard_msgs in attribute [logic_capability qa source] Cleap.Bridge.P11Alias.m6_sourceA

/--
error: logic: `Cleap.Bridge.B8Refusals.src_inst` does not state the capability `source` of `Cleap.Bridge.P11Query.qa`: the statement is fixed, with the context `Cleap.Bridge.P11Query.qa.ctx`, the term `source% Cleap.Bridge.P11Query.qa` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected
  SourceLevelA qa.ctx
    (Tm.free.let_
      (((Tm.var Source.Var.here).fst.let_
            (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Tm.var Source.Var.here)))
    Faithful.enc qa.L
A theorem about another term or encoding registers as `paired`; an equivalence with `source% Cleap.Bridge.P11Query.qa` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`).
differs in: the instances
the instances, in the theorem's type:
  jointW
and rebuilt here:
  Std.ProdBranch.instJointSem
Two encodings or instances that agree as functions are still different statements: a transport theorem from the checked statement to this one is the way across; nothing is transported automatically (H7 of doc/TASK-E8.md).
-/
#guard_msgs in attribute [logic_capability qa source] src_inst

-- No slot was written: `qa` has no `source` registration here.
/--
error: Unknown constant `qa`
-/
#guard_msgs in #eval do
  return Cleap.Meta.slotFind (← Lean.getEnv) (Cleap.Meta.Capability.source.key ``qa)

/-! ## T6: P11's mutants through the new route

A mutant is refused by the claim that refused it before: `qa`'s joint source theorem is not the
mutant's (its program differs), so it can't be registered as the mutant's `source`, and nothing
derives soundness against `qa`'s term for it. -/

/--
error: logic: `Cleap.Bridge.P11Query.qa_sourceA` does not state the capability `source` of `Cleap.Bridge.P11Mutants.i2`: the statement is fixed, with the context `Cleap.Bridge.P11Mutants.i2.ctx`, the term `source% Cleap.Bridge.P11Mutants.i2` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected
  SourceLevelA P11Mutants.i2.ctx
    (Tm.free.let_
      (((Tm.var Source.Var.here).snd.let_
            (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Tm.var Source.Var.here)))
    Faithful.enc P11Mutants.i2.L
A theorem about another term or encoding registers as `paired`; an equivalence with `source% Cleap.Bridge.P11Mutants.i2` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`).
differs in: the reading, the program
the reading, in the theorem's type:
  Tm.free.let_
    (((Tm.var Source.Var.here).fst.let_ (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
      (Tm.var Source.Var.here))
and rebuilt here:
  Tm.free.let_
    (((Tm.var Source.Var.here).snd.let_ (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
      (Tm.var Source.Var.here))
the program, in the theorem's type:
  qa.L
and rebuilt here:
  P11Mutants.i2.L
-/
#guard_msgs in attribute [logic_capability Cleap.Bridge.P11Mutants.i2 source] qa_sourceA

/--
error: logic: `Cleap.Bridge.P11Query.qa_sourceA` does not state the capability `source` of `Cleap.Bridge.P11Mutants.i3`: the statement is fixed, with the context `Cleap.Bridge.P11Mutants.i3.ctx`, the term `source% Cleap.Bridge.P11Mutants.i3` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected
  SourceLevelA P11Mutants.i3.ctx
    (Tm.free.let_
      (Tm.free.let_
        (((Tm.var Source.Var.here.there).fst.let_
              (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
          (Tm.var Source.Var.here))))
    Faithful.enc P11Mutants.i3.L
A theorem about another term or encoding registers as `paired`; an equivalence with `source% Cleap.Bridge.P11Mutants.i3` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`).
differs in: the context, the reading, the program
the context, in the theorem's type:
  qa.ctx
and rebuilt here:
  P11Mutants.i3.ctx
the reading, in the theorem's type:
  Tm.free.let_
    (((Tm.var Source.Var.here).fst.let_ (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
      (Tm.var Source.Var.here))
and rebuilt here:
  Tm.free.let_
    (Tm.free.let_
      (((Tm.var Source.Var.here.there).fst.let_
            (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Tm.var Source.Var.here)))
the program, in the theorem's type:
  qa.L
and rebuilt here:
  P11Mutants.i3.L
-/
#guard_msgs in attribute [logic_capability Cleap.Bridge.P11Mutants.i3 source] qa_sourceA

end Cleap.Bridge.B8Refusals
