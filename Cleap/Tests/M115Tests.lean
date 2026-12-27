import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M115Parts
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.R1Client
import Cleap.Std.Add

/-!
# Cleap.Tests.M115Tests: a proof for the inputs that are written as numbers, a test for the rest (step M115)

doc/trace/M115.md. `M115Parts.mix?` finds which inputs are proved and which are tested. The command's message with that smaller test is compared with its message as it is.
-/

open Lean Meta Elab Term Command
open Cleap.Source (Val Env Total Ty Ctx)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M115Parts

namespace Cleap.Tests.M115Tests

/-! ## Which parts are proved -/

/-- How the parts are dealt with, one text per input. -/
def texts : Nat → Expr → List String
  | 0, _ => ["too deep"]
  | n + 1, e =>
    if e.isAppOf ``Parts.nil then [] else
    let (l, r) := (e.appFn!.appArg!, e.appArg!)
    if e.isAppOf ``Part.number then ["number"]
    else if e.isAppOf ``Part.succ then (texts n r).map ("succ " ++ ·)
    else if e.isAppOf ``Part.pair then [s!"({", ".intercalate (texts n l ++ texts n r)})"]
    else if e.isAppOf ``Parts.cons then texts n l ++ texts n r
    else if e.isAppOf ``Parts.tested then ["together"]
    else ["tested"]

/-- Aliases: reducible, ordinary, irreducible. -/
abbrev near : Val .nat := .ofNat (10 ^ 30)
def three : Val .nat := .ofNat 3
@[irreducible] def shut : Val .nat := .ofNat 3
def hidden : Val .nat := .succ .bot
abbrev whole : Env [.nat, .nat] := .cons near (.cons hidden .nil)

/-- The parts found for an environment of three numbers. -/
def ways (env : Term) (Γ : Term) : TermElabM String := do
  let ρ ← elabTermEnsuringType env (← elabTerm (← `(Env $Γ)) none)
  synthesizeSyntheticMVarsNoPostponing
  let found ← parts 100 (← instantiateMVars ρ)
  check found.parts
  return s!"{", ".intercalate (texts 100 found.parts)}{if found.proved then "" else "; nothing is proved"}"

/--
info: number, tested, number
number, tested, number
succ number, tested, number
tested, tested, tested; nothing is proved
number, tested
(number, tested), number
(tested, number)
-/
#guard_msgs in
run_meta TermElabM.run' do
  let three ← `([.nat, .nat, .nat])
  logInfo ("\n".intercalate [
    ← ways (← `(.cons (.ofNat 3) (.cons (.succ .nzero) (.cons (.ofNat (10 ^ 30)) .nil)))) three,
    ← ways (← `(.cons near (.cons .bot (.cons M115Tests.three .nil)))) three,
    ← ways (← `(.cons (.succ near) (.cons hidden (.cons near .nil)))) three,
    ← ways (← `(.cons shut (.cons .nzero (.cons hidden .nil)))) three,
    ← ways (← `(whole)) (← `([.nat, .nat])),
    ← ways (← `(.cons (.pair near hidden) (.cons near .nil))) (← `([.pair .nat .nat, .nat])),
    ← ways (← `(.cons (.pair .bot near) .nil)) (← `([.pair .nat .nat]))])

/-! ## The smaller test

It refuses an unknown wherever it stands beside numbers, also deep in a pair, and doesn't count the numbers. -/

/-- A number, another input, a number. -/
def among (n : Nat) (v : Val .nat) (m : Nat) : Parts (.cons (.ofNat n) (.cons v (.cons (.ofNat m) .nil))) := .cons (.number n) (.cons (.tested v) (.cons (.number m) .nil))

example (n m : Nat) : (among n .bot m).test = false := rfl
example (n m : Nat) : (among n (.succ .nzero) m).test = true := rfl
example (n : Nat) : (Parts.cons (.pair (.succ (.number n)) (.tested hidden)) .nil).test = false := rfl

/-- **An unknown can't pass as a number.** Whatever parts are given for an environment with an unknown, their test fails. -/
example (n m : Nat) (ps : Parts (.cons (.ofNat n) (.cons (.bot : Val .nat) (.cons (.ofNat m) .nil)))) : ps.test = false :=
  Bool.eq_false_iff.mpr fun h => nomatch (ps.test_iff.mp h).2.1

/-! ## The messages -/

/-- Shows the message of an answer, as the command makes it and with the smaller test, if they are the same; and whether the smaller test was used. -/
elab "both_ways " e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) <| liftTermElabM do
  let asked ← NegShow.ask e
  let mix ← mix? asked
  if let some (reply, same) := mix then
    check same
    let some (_, l, r) := (← inferType same).eq? | throwError "no equation"
    unless ← isDefEq l asked.answer do throwError "about another answer"
    unless r == reply do throwError "about another reply"
  let old ← NegShow.answerText e
  let new ← answerText e
  unless old == new do throwError "two messages:\n{old}\n{new}"
  logInfo m!"{if mix.isSome then "mixed" else "as it is"}: {new}"

/-- Only the message with the smaller test. -/
elab "mixed_way " e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) <| liftTermElabM do logInfo (← answerText e)

open Cleap.Std (N)

/-- `lo ≤ a ≤ b`, and `a + b` is the result. No guard reads `z`. -/
@[logic] def spare : N :=
  let lo : N := free; let _z : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(a ≤ b) &> Cleap.Std.add a b

#logic_graph spare public lo _z
#logic_neg_table spare rules [guardAtom, letFree, guardsClash]

def run : RunReport spare.ctx spare.L := ⟨0, defaultSchedule, 2⟩

/-! An unused large input beside one that isn't written as a number, for any result and for one value. -/

/--
info: has a result: 4, with a = 2 and b = 2 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
mixed_way spare.replyAny (Request.any (.cons near (.cons (.succ (.succ .nzero)) .nil))) run
/--
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
mixed_way spare.reply (Request.value (.cons near (.cons (.succ (.succ .nzero)) .nil)) (.ofNat 4)) run
/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
mixed_way spare.reply (Request.value (.cons near (.cons (.succ (.succ .nzero)) .nil)) (.ofNat 3)) run

/-! The same messages as the command's. -/

/--
info: mixed: has a result: 4, with a = 2 and b = 2 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
both_ways spare.replyAny (Request.any (.cons (.ofNat 7) (.cons (.succ (.succ .nzero)) .nil))) run
/--
info: mixed: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
both_ways spare.reply (Request.value (.cons (.succ .nzero) (.cons (.ofNat 2) .nil)) (.ofNat 4)) run
/--
info: mixed: unanswered: no rule of the table applies (the checker is exact for the table at this input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
both_ways spare.reply (Request.value (.cons (.succ .nzero) (.cons (.ofNat 2) .nil)) (.ofNat 3)) run

/-! An unknown among numbers. -/

/--
info: unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
mixed_way spare.replyAny (Request.any whole) run
/--
info: mixed: unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
both_ways spare.replyAny (Request.any (.cons (.succ .bot) (.cons (.ofNat 2) .nil))) run
/--
info: mixed: unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
both_ways spare.reply (Request.value (.cons .bot (.cons three .nil)) (.ofNat 4)) run

/-! Nothing written as a number: the command's own test stays. -/

/--
info: as it is: has a result: 2, with a = 1 and b = 1 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
both_ways spare.replyAny (Request.any (.cons shut (.cons (.succ .nzero) .nil))) run

/-! A pair, with an unknown and without. -/

open R1Client in
/--
info: mixed: certified: no result at this input, by the rule guardProjAtom (tree guardProjAtom; witnessed at the canonical valuation of the input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
both_ways G4Tutorial.qa.reply (.make (.pair (.ofNat 0) (.succ .nzero)) (.pair (.ofNat 0) (.ofNat 7))) round1
open R1Client in
/--
info: mixed: unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: none
-/
#guard_msgs in
both_ways G4Tutorial.qa.reply (.make (.pair (.ofNat 0) .bot) (.pair (.ofNat 0) (.ofNat 7))) round1

/-! ## Wrong proofs -/

/-- Whether the kernel accepts parts for an environment. -/
def accepts (ps ρ : Term) : TermElabM Bool := do
  let proof ← elabTermAndSynthesize ps none
  let statement := mkApp2 (mkConst ``Parts) (← elabTermAndSynthesize (← `(([.nat, .nat] : Ctx))) none) (← elabTermAndSynthesize (← `(($ρ : Env [.nat, .nat]))) none)
  let decl := .defnDecl { name := `_m115, levelParams := [], type := statement, value := proof, hints := .abbrev, safety := .safe }
  return (← getEnv).addDeclCore 0 1000 decl none matches .ok _

/-! Parts for other inputs, and parts that leave one out, are refused. -/

/-- info: [true, false, false] -/
#guard_msgs in
run_meta TermElabM.run' do
  let ps ← `(Parts.cons (.number 3) (.cons (.number 5) .nil))
  logInfo m!"{← [(ps, ← `(.cons three (.cons (.ofNat 5) .nil))), (ps, ← `(.cons three (.cons .bot .nil))),
    (← `(Parts.cons (.number 3) .nil), ← `(.cons three (.cons .bot .nil)))].mapM fun (p, ρ) => accepts p ρ}"

/-- Whether the reply to one request is accepted as confirmed by the mixed answer to another. -/
def borrows (mine other : Term) : TermElabM Bool := do
  let (mine, other) := (← NegShow.ask mine, ← NegShow.ask other)
  let some (mixed, same) ← mix? other | throwError "not mixed"
  let shown := mkApp (← other.shown).appFn! mixed
  let lit ← withOptions NegShow.options do withTransparency .all (NegShow.normal NegTableGen.readDepth shown)
  let claim ← (← NegShow.wholeClaim shown lit).about (← mine.shown) same
  return (← NegShow.confirms claim) matches .ok _

/-- info: [true, false] -/
#guard_msgs in
run_meta TermElabM.run' do
  let other ← `(spare.reply (Request.value (.cons (.ofNat 7) (.cons (.succ .nzero) .nil)) (.ofNat 4)) run)
  logInfo m!"{← [other, ← `(spare.reply (Request.value (.cons (.ofNat 7) (.cons (.succ .bot) .nil)) (.ofNat 4)) run)].mapM (borrows · other)}"

/-- info: 'Cleap.Bridge.M115Parts.mixed_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms mixed_eq
/-- info: 'Cleap.Bridge.M115Parts.mixed_settled' depends on axioms: [propext] -/
#guard_msgs in #print axioms mixed_settled

end Cleap.Tests.M115Tests
