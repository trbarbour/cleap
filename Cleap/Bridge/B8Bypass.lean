import Cleap.Bridge.B8Refusals

/-!
# Step B8.3: the claims command re-checks the registered joint source theorem (T4, T5)

doc/TASK-B8.md, C2; Fable's ruling 1. Registration refuses a theorem that is not the query's
(`Cleap.Bridge.B8Refusals`), so the command's own check can only be reached by an entry that
didn't pass through registration. **Test only:** this module writes the registry directly, as an
import of two disagreeing modules would (the precedent is `Cleap.Bridge.LawsDiamond`); no library
API writes a slot unchecked. It is isolated from the client of T1 (`Cleap.Bridge.B8Client`) and
loaded apart from the audit's job.

Each refusal names what differs and adds no declaration (`#unchanged`).
-/

namespace Cleap.Bridge.B8Bypass

open Lean Elab Command
open Cleap.Bridge.P11Query

/-- `#unchanged cmd`: runs `cmd`, catching its error, and says whether a declaration was added. -/
elab "#unchanged " c:command : command => do
  let n₀ := (← getEnv).constants.map₂.toList.length
  elabCommand c
  let n₁ := (← getEnv).constants.map₂.toList.length
  logInfo m!"declarations added: {n₁ - n₀}"

/-- Puts `thm` in `qa`'s `source` slot as an import would, replacing `old?` there. -/
def putSource (thm : Name) (old? : Option Name) : CommandElabM Unit := do
  let key := Cleap.Meta.Capability.source.key `Cleap.Bridge.P11Query.qa
  modifyEnv fun env =>
    let env := Cleap.Meta.capabilityExt.addEntry env (key, thm)
    match old? with
    | some old => Cleap.Meta.replacedExt.addEntry env (Cleap.Meta.replacedKey key old, thm)
    | none => env

/-! ## The program differs -/

run_cmd putSource ``Cleap.Bridge.P11Alias.m6_sourceA none

/--
error: #logic_derive_claims: the registered joint source theorem `Cleap.Bridge.P11Alias.m6_sourceA` of `Cleap.Bridge.P11Query.qa` does not have the statement the query fixes
  SourceLevelA qa.ctx
    (Source.Tm.free.let_
      (((Source.Tm.var Source.Var.here).fst.let_
            (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Source.Tm.var Source.Var.here)))
    Faithful.enc qa.L
It states
  SourceLevelA P11Alias.m6.ctx
    (Source.Tm.free.let_
      ((Source.Tm.var Source.Var.here).let_
        (((Source.Tm.var Source.Var.here).fst.let_
              (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
          (((Source.Tm.var Source.Var.here).fst.eq (Source.Tm.var Source.Var.here).snd).guard
            ((Source.Tm.var Source.Var.here).fst.pair (Source.Tm.var Source.Var.here).snd)))))
    Faithful.enc P11Alias.m6.L
differs in: the reading, the program
the reading, in the theorem's type:
  Source.Tm.free.let_
    ((Source.Tm.var Source.Var.here).let_
      (((Source.Tm.var Source.Var.here).fst.let_
            (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (((Source.Tm.var Source.Var.here).fst.eq (Source.Tm.var Source.Var.here).snd).guard
          ((Source.Tm.var Source.Var.here).fst.pair (Source.Tm.var Source.Var.here).snd))))
and rebuilt here:
  Source.Tm.free.let_
    (((Source.Tm.var Source.Var.here).fst.let_
          (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
      (Source.Tm.var Source.Var.here))
the program, in the theorem's type:
  P11Alias.m6.L
and rebuilt here:
  qa.L
Nothing is added (C2 of doc/TASK-B8.md).
---
info: declarations added: 0
-/
#guard_msgs in #unchanged #logic_derive_claims qa

/-! ## The instances differ -/

run_cmd putSource ``Cleap.Bridge.B8Refusals.src_inst (some ``Cleap.Bridge.P11Alias.m6_sourceA)

/--
error: #logic_derive_claims: the registered joint source theorem `Cleap.Bridge.B8Refusals.src_inst` of `Cleap.Bridge.P11Query.qa` does not have the statement the query fixes
  SourceLevelA qa.ctx
    (Source.Tm.free.let_
      (((Source.Tm.var Source.Var.here).fst.let_
            (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Source.Tm.var Source.Var.here)))
    Faithful.enc qa.L
It states
  SourceLevelA qa.ctx
    (Source.Tm.free.let_
      (((Source.Tm.var Source.Var.here).fst.let_
            (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Source.Tm.var Source.Var.here)))
    Faithful.enc qa.L
differs in: the instances
the instances, in the theorem's type:
  B8Refusals.jointW
and rebuilt here:
  Std.ProdBranch.instJointSem
Two encodings or instances that agree as functions are still different statements: a transport theorem from the checked statement to this one is the way across; nothing is transported automatically (H7 of doc/TASK-E8.md).
Nothing is added (C2 of doc/TASK-B8.md).
---
info: declarations added: 0
-/
#guard_msgs in #unchanged #logic_derive_claims qa

/-! ## The context, the reading, the encoding differ -/

run_cmd putSource ``Cleap.Bridge.B8Refusals.src_ctx (some ``Cleap.Bridge.B8Refusals.src_inst)

/--
error: #logic_derive_claims: the registered joint source theorem `Cleap.Bridge.B8Refusals.src_ctx` of `Cleap.Bridge.P11Query.qa` does not have the statement the query fixes
  SourceLevelA qa.ctx
    (Source.Tm.free.let_
      (((Source.Tm.var Source.Var.here).fst.let_
            (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Source.Tm.var Source.Var.here)))
    Faithful.enc qa.L
It states
  SourceLevelA B8Refusals.ctxW
    (Source.Tm.free.let_
      (((Source.Tm.var Source.Var.here).fst.let_
            (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Source.Tm.var Source.Var.here)))
    Faithful.enc qa.L
differs in: the context
the context, in the theorem's type:
  B8Refusals.ctxW
and rebuilt here:
  qa.ctx
Nothing is added (C2 of doc/TASK-B8.md).
---
info: declarations added: 0
-/
#guard_msgs in #unchanged #logic_derive_claims qa

run_cmd putSource ``Cleap.Bridge.B8Refusals.src_read (some ``Cleap.Bridge.B8Refusals.src_ctx)

/--
error: #logic_derive_claims: the registered joint source theorem `Cleap.Bridge.B8Refusals.src_read` of `Cleap.Bridge.P11Query.qa` does not have the statement the query fixes
  SourceLevelA qa.ctx
    (Source.Tm.free.let_
      (((Source.Tm.var Source.Var.here).fst.let_
            (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Source.Tm.var Source.Var.here)))
    Faithful.enc qa.L
It states
  SourceLevelA qa.ctx B8Refusals.readW Faithful.enc qa.L
differs in: the reading
the reading, in the theorem's type:
  B8Refusals.readW
and rebuilt here:
  Source.Tm.free.let_
    (((Source.Tm.var Source.Var.here).fst.let_
          (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
      (Source.Tm.var Source.Var.here))
Nothing is added (C2 of doc/TASK-B8.md).
---
info: declarations added: 0
-/
#guard_msgs in #unchanged #logic_derive_claims qa

run_cmd putSource ``Cleap.Bridge.B8Refusals.src_enc (some ``Cleap.Bridge.B8Refusals.src_read)

/--
error: #logic_derive_claims: the registered joint source theorem `Cleap.Bridge.B8Refusals.src_enc` of `Cleap.Bridge.P11Query.qa` does not have the statement the query fixes
  SourceLevelA qa.ctx
    (Source.Tm.free.let_
      (((Source.Tm.var Source.Var.here).fst.let_
            (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Source.Tm.var Source.Var.here)))
    Faithful.enc qa.L
It states
  SourceLevelA qa.ctx
    (Source.Tm.free.let_
      (((Source.Tm.var Source.Var.here).fst.let_
            (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Source.Tm.var Source.Var.here)))
    B8Refusals.encW qa.L
differs in: the encoding
the encoding, in the theorem's type:
  B8Refusals.encW
and rebuilt here:
  Faithful.enc
Two encodings or instances that agree as functions are still different statements: a transport theorem from the checked statement to this one is the way across; nothing is transported automatically (H7 of doc/TASK-E8.md).
Nothing is added (C2 of doc/TASK-B8.md).
---
info: declarations added: 0
-/
#guard_msgs in #unchanged #logic_derive_claims qa

/-! ## T5: two registrations of one query, neither replacing the other -/

/-- A second proof of `qa`'s joint source theorem, as another module might register it. -/
theorem qa_sourceA' : Cleap.Bridge.SourceLevelA qa.ctx (source% qa) Cleap.Bridge.Faithful.enc qa.L :=
  qa_sourceA

run_cmd putSource ``qa_sourceA (some ``Cleap.Bridge.B8Refusals.src_enc)
run_cmd putSource ``qa_sourceA' none

/--
error: #logic_derive_claims: the slots of `Cleap.Bridge.P11Query.qa` are not read while one is in conflict: logic: the slot `source` of `Cleap.Bridge.P11Query.qa` is filled by 2 registrations, none of which replaces the others: `Cleap.Bridge.B8Bypass.qa_sourceA'` (module `Cleap.Bridge.B8Bypass`), `Cleap.Bridge.P11Query.qa_sourceA` (module `Cleap.Bridge.B8Bypass`); imported modules that fill one slot are diagnosed at the first command that reads it (Y6 of doc/TASK-B5.md)
---
info: declarations added: 0
-/
#guard_msgs in #unchanged #logic_derive_claims qa

end Cleap.Bridge.B8Bypass
