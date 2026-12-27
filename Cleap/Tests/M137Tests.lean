import Cleap.Bridge.M137Cheap
import Cleap.Tests.M115Tests

/-!
# Cleap.Tests.M137Tests: whether the finder is asked, and its rows, without counting a number (step M137)

doc/trace/M137.md. Small inputs are compared with step M39's test and with today's rows. For the large ones the kernel confirms the verdict, as a statement about step M39's test.
-/

open Lean Meta Elab Term Command
open Cleap.Source (Ctx Ty Tm Var Val Env Total)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M33First (Ask)
open Cleap.Bridge.M115Parts (Parts)
open Cleap.Bridge.M137Cheap
open Cleap.Tests.M115Tests

namespace Cleap.Tests.M137Tests

/-! ## Terms -/

/-- `lo ≤ a`, and `a` is the result; `lo` is the first input. -/
def above : Tm [.nat, .nat] .nat := .let_ .free (.guard (.atom .le [(1, .there .here), (-1, .here)] 0) (.var .here))
/-- The same, beside a pair that nothing reads. -/
def beside : Tm [.nat, .pair .nat .nat] .nat := .let_ .free (.guard (.atom .le [(1, .there .here), (-1, .here)] 0) (.var .here))
/-- A choice: outside the grammar. -/
def either : Tm [.nat, .nat] .nat := .choice (.var .here) (.var (.there .here))

def huge : Val .nat := .ofNat (10 ^ 30)

/-! ## Any request -/

instance : NegShow.FromExpr Con := ⟨fun k e => do
  let fs ← NegShow.fieldsOf e ``Con.mk 0 3
  return ⟨← NegShow.from? k fs[0]!, ← NegShow.from? k fs[1]!, ← NegShow.from? k fs[2]!⟩⟩

/-- What is seen of a request, and its rows if it is eligible. `small`: also step M39's test and today's rows are read, and must be the same. The kernel confirms the verdict every time, and `know` must say the same. -/
def seen (small : Bool) (t : Target) : MetaM MessageData := do
  let s ← look t
  let b := s matches .asked _
  let h ← proof t b
  let statement ← mkEq (← t.eligible) (toExpr b)
  if let .error _ ← NegShow.confirms { statement, proof := h } then throwError "the kernel refuses the verdict"
  if small then
    unless (← withTransparency .all (whnf statement.appFn!.appArg!)).isConstOf (if b then ``true else ``false) do throwError "step M39's test says something else"
  let k ← know t
  match s with
  | .refused why =>
    unless k matches .refused _ do throwError "the term that was read isn't refused"
    if let .refused why' := k then unless why' = why do throwError "refused for another reason: {why'.text}"
    return m!"refused: {why.text}"
  | .asked ps =>
    let new ← withTransparency .all (NegShow.normal NegTableGen.readDepth (← rowsOf t ps))
    if small then
      let old ← withTransparency .all (NegShow.normal NegTableGen.readDepth (← mkAppM ``plainRows #[← t.env, t.body, t.ask]))
      unless old == new do throwError "other rows:\n{old}\n{new}"
    let some (n, gs) := (NegShow.from? NegTableGen.readDepth new : Option (Nat × List Con)) | throwError "rows that aren't read: {new}"
    let .rows n' gs' := k | throwError "the term that was read is refused"
    unless n = n' && gs = gs' do throwError "other rows from the term that was read"
    return m!"asked: {n} unknowns, rows {gs.map fun g => (g.guard, g.cs, g.k)}"

elab "see " small:(&"small ")? "(" alone:term ", " input:term ", " body:term ", " ask:term ")" : command =>
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) <| liftTermElabM do
    let body ← elabTermAndSynthesize body none
    let .app (.app _ Γ) a ← whnf (← inferType body) | throwError "no term"
    let t : Target := {
      alone := ← elabTermAndSynthesize alone (mkConst ``Bool), input := ← elabTermEnsuringType input (← mkAppM ``Inp #[Γ]), body
      ask := ← elabTermAndSynthesize ask (mkApp (mkConst ``Ask) a) }
    synthesizeSyntheticMVarsNoPostponing
    logInfo (← seen small.isSome { t with input := ← instantiateMVars t.input })

elab "see_reply " small:(&"small ")? e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) <| liftTermElabM do
  logInfo (← seen small.isSome (← Target.of (← NegShow.ask e)))

/-! ### In the grammar -/

/--
info: asked: 1 unknowns, rows [(1, ([-1], 3))]
-/
#guard_msgs in
see small (true, .cons (.ofNat 3) (.cons (.ofNat 5) .nil), above, .any)
/--
info: asked: 1 unknowns, rows [(1, ([-1], 3)), (0, ([1], -7)), (0, ([-1], 7))]
-/
#guard_msgs in
see small (true, .cons (.ofNat 3) (.cons (.succ .nzero) .nil), above, .value (.ofNat 7) (Total.ofNat 7))
/-! The number that a guard reads. -/
/--
info: asked: 1 unknowns, rows [(1, ([-1], 1000000000000000000000000000000))]
-/
#guard_msgs in
see (true, .cons huge (.cons huge .nil), above, .any)
/--
info: asked: 1 unknowns, rows [(1, ([-1], 1000000000000000000000000000001)),
 (0, ([1], -1000000000000000000000000000000)),
 (0, ([-1], 1000000000000000000000000000000))]
-/
#guard_msgs in
see (true, .cons (.succ huge) (.cons (.succ .nzero) .nil), above, .value huge (Total.ofNat _))

/-! ### Refused -/

/--
info: refused: an answer is supplied, or all rules are asked for
-/
#guard_msgs in
see small (false, .cons (.ofNat 3) (.cons .bot .nil), above, .any)
/--
info: refused: the term isn't in the grammar, or the value's equation isn't read
-/
#guard_msgs in
see small (true, .cons (.ofNat 3) (.cons .bot .nil), either, .any)
/--
info: refused: an input isn't total
-/
#guard_msgs in
see small (true, .cons (.ofNat 3) (.cons .bot .nil), above, .any)
/--
info: refused: an input isn't total
-/
#guard_msgs in
see (true, .cons huge (.cons (.succ .bot) .nil), above, .any)
/-! A choice is refused before any input is looked at. -/
/--
info: refused: the term isn't in the grammar, or the value's equation isn't read
-/
#guard_msgs in
see (true, .cons huge (.cons huge .nil), either, .any)

/-! ### A pair, with an unknown and without -/

/--
info: asked: 1 unknowns, rows [(1, ([-1], 3))]
-/
#guard_msgs in
see (true, .cons (.ofNat 3) (.cons (.pair huge huge) .nil), beside, .any)
/--
info: refused: an input isn't total
-/
#guard_msgs in
see (true, .cons (.ofNat 3) (.cons (.pair huge .bot) .nil), beside, .any)
/--
info: refused: an input isn't total
-/
#guard_msgs in
see small (true, .cons (.ofNat 3) (.cons (.pair (.succ .bot) (.ofNat 2)) .nil), beside, .any)

/-! ## Requests of the command -/

/--
info: asked: 2 unknowns, rows [(1, ([0, -1], 2)), (2, ([-1, 1], 0))]
-/
#guard_msgs in
see_reply small spare.replyAny (Request.any (.cons (.ofNat 7) (.cons (.ofNat 2) .nil))) run
/-! For one value: the result is `a + b`, and that equation isn't a difference. -/
/--
info: refused: the term isn't in the grammar, or the value's equation isn't read
-/
#guard_msgs in
see_reply small spare.reply (Request.value (.cons (.ofNat 7) (.cons (.succ .nzero) .nil)) (.ofNat 4)) run
/--
info: refused: an answer is supplied, or all rules are asked for
-/
#guard_msgs in
see_reply small spare.reply (Request.value (.cons (.ofNat 7) (.cons (.ofNat 2) .nil)) (.ofNat 4) (listAll := true)) run
open R1Client in
/--
info: refused: the term isn't in the grammar, or the value's equation isn't read
-/
#guard_msgs in
see_reply small G4Tutorial.qa.reply (.make (.pair (.ofNat 0) (.ofNat 7)) (.pair (.ofNat 0) (.ofNat 7))) round1
/-! With a direct refutation, which would be an answer. -/
open R1Client in
/--
info: refused: an answer is supplied, or all rules are asked for
-/
#guard_msgs in
see_reply small G4Tutorial.qa.reply req28d round1

/-! ## Every kind of term is read -/

/-- Reads a term, and compares its text with the text of the term itself. -/
elab "rereads " body:term : command => do
  let text ← liftTermElabM do
    let e ← elabTermAndSynthesize body none
    let .app (.app _ Γ) a ← whnf (← inferType e) | throwError "no term"
    let normal (e : Expr) : MetaM Expr := withTransparency .all (NegShow.normal 1000 e)
    let (some Γ, some a) := ((NegShow.from? 1000 (← normal Γ) : Option Ctx), (NegShow.from? 1000 (← normal a) : Option Ty)) | throwError "a type"
    let some t := readTm 1000 Γ a (← normal e) | throwError "not read"
    return toString (repr t)
  elabCommand (← `(#guard toString (repr $body) == $(quote text)))

rereads (above)
rereads (either)
rereads (.fst (.pair (.succ .nzero) (.choice .zero .one)) : Tm [.bit] .nat)
rereads (.snd (.pair (.failed : Tm _ .bit) (.var (.there .here))) : Tm [.bit, .nat] .nat)
rereads (.caseBit (.eq .free (.var .here)) (.caseNat (.var .here) .failed (.var .here)) (.recNat (.var .here) .nzero (.succ (.var .here))) : Tm [.nat] .nat)
rereads (.guard (.atom .eq [(-2, .here), (3, .there (.there .here))] (-7)) (.checked .monus .here (.there (.there .here))) : Tm [.nat, .bit, .nat] .nat)

/-! ## What isn't assumed

An unknown can't pass, whatever parts are given, and a wrong verdict has no proof. -/

example (n : Nat) (ps : Parts (Inp.env (Γ := [.nat, .nat]) (.cons (.ofNat n) (.cons .bot .nil)))) : verdict true (Γ := [.nat, .nat]) (.cons (.ofNat n) (.cons .bot .nil)) ps above .any = some .undefined := by
  have h : ps.test = false := Bool.eq_false_iff.mpr fun h => nomatch (ps.test_iff.mp h).2.1
  show (if true = true then if shape above .any = true then if ps.test = true then none else some Why.undefined else _ else _) = _
  rw [h]; rfl

/-- info: [true, false] -/
#guard_msgs in
run_meta TermElabM.run' do
  let input ← elabTermAndSynthesize (← `((.cons huge (.cons .bot .nil) : Env [.nat, .nat]))) none
  let t : Target := { alone := mkConst ``true, input, body := mkConst ``above, ask := ← elabTermAndSynthesize (← `((.any : Ask .nat))) none }
  let accepted (b : Bool) : MetaM Bool := do
    let test ← t.eligible
    return (← NegShow.confirms { statement := ← mkEq test (toExpr b), proof := ← proof t b }) matches .ok _
  logInfo m!"{[← accepted false, ← accepted true]}"

/-- info: 'Cleap.Bridge.M137Cheap.verdict_eligible' depends on axioms: [propext] -/
#guard_msgs in #print axioms verdict_eligible
/-- info: 'Cleap.Bridge.M137Cheap.numRows_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms numRows_eq
/-- info: 'Cleap.Bridge.M137Cheap.gets_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms gets_eq
/-- info: 'Cleap.Bridge.M137Cheap.rows_eq' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms rows_eq

end Cleap.Tests.M137Tests
