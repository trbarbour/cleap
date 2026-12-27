import Cleap.Bridge.M129Pairs
import Cleap.Bridge.R1Client

/-!
# Cleap.Tests.M129Tests: a proof for inputs that are pairs of written numbers (step M129)

doc/trace/M129.md. The queries are the tutorial's `qa`, whose input is a pair of numbers. No generated query takes a pair of pairs, so deeper ones are tested by their environments.
-/

open Lean Meta Elab Term
open Cleap.Source (Ty Val Env Total)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M129Pairs
open Cleap.Bridge.R1Client Cleap.Bridge.G4Tutorial

namespace Cleap.Tests.M129Tests

/-! ## Which inputs have a proof -/

/-- An environment, with holes if it has some. -/
def environment (env : Term) : TermElabM Expr := do
  let ρ ← elabTerm env none
  synthesizeSyntheticMVars
  instantiateMVars ρ

/-- For each form: "proved", if a proof is found that the kernel accepts for this environment; else "tested". -/
def outcome (env : Term) : TermElabM (List String) := do
  let ρ ← environment env
  [Form.steps, .tree].mapM fun form => do
    let some proof ← written? form ρ | return "tested"
    let claim : NegShow.Claim := { statement := ← mkAppM ``EnvTotal #[ρ], proof }
    unless (← NegShow.confirms claim) matches .ok _ do throwError "a wrong proof"
    return "proved"

abbrev big : Val .nat := .ofNat (10 ^ 30)
def three : Val .nat := .ofNat 3
/-- The left part of the left part …, so as uneven as can be. -/
def uneven : Val (.pair (.pair (.pair (.pair .nat .nat) .nat) .nat) .nat) := .pair (.pair (.pair (.pair big three) (.ofNat 5)) big) three

def TwiceTy : Nat → Ty
  | 0 => .nat
  | n + 1 => .pair (TwiceTy n) (TwiceTy n)
/-- Every part twice: `2 ^ n` leaves. -/
def twice : (n : Nat) → Val (TwiceTy n)
  | 0 => big
  | n + 1 => .pair (twice n) (twice n)

/-- info: [[proved, proved], [proved, proved], [proved, proved], [proved, proved], [proved, proved]] -/
#guard_msgs in
run_meta TermElabM.run' do
  logInfo m!"{← [← `(Env.cons (.pair (.ofNat 3) big) .nil), ← `(Env.cons uneven (.cons three .nil)), ← `(Env.cons (twice 50) .nil), ← `(Env.cons three (.cons big .nil)), ← `((.nil : Env []))].mapM outcome}"

/-! The test stays: an unknown, also a hidden one; a number written as a successor; a bit; and a part that isn't known yet. One such leaf is enough. -/

def hidden : Val .nat := .succ .bot
def deepUnknown : Val (.pair (.pair .nat .nat) (.pair .nat .nat)) := .pair (.pair big three) (.pair three .bot)

/-- info: [[tested, tested], [tested, tested], [tested, tested], [tested, tested], [tested, tested]] -/
#guard_msgs in
run_meta TermElabM.run' do
  logInfo m!"{← [← `(Env.cons (.pair three hidden) .nil), ← `(Env.cons deepUnknown .nil), ← `(Env.cons (.pair big (.succ .nzero)) .nil), ← `(Env.cons (.pair .one big) .nil),
    ← `(Env.cons (.pair big (?part : Val .nat)) .nil)].mapM outcome}"

/-! ## The messages -/

/-- The message of an answer with each form, if it is the command's, and whether the test is replaced. -/
def message (answer : Term) (compare : Bool := true) : TermElabM String := withOptions NegShow.options do
  let asked ← NegShow.ask answer
  let texts ← [Form.steps, .tree].mapM fun form => do
    let settled ← settle? form asked
    if let some (reply, same) := settled then
      check same
      let some (_, l, r) := (← inferType same).eq? | throwError "no equation"
      unless (← isDefEq l asked.answer) && r == reply do throwError "about another answer"
    return s!"{if settled.isSome then "proved" else "tested"}: {← asked.text settled}"
  let some first := texts.head? | throwError "no form"
  unless texts.all (· == first) do throwError "the forms differ"
  if compare then unless first.endsWith (← NegShow.answerText answer) do throwError "the command says something else"
  return first

/-! The tutorial's three requests; the last has an unknown. -/

/--
info: proved: certified: no result at this input, by the rule guardProjAtom (tree guardProjAtom; witnessed at the canonical valuation of the input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
run_meta TermElabM.run' do logInfo (← message (← `(qa.reply req07 round1)))

/--
info: proved: unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: undecided: the requested value is not a number, so its preimages are not read
cuts of the round, beside the outcome: none
-/
#guard_msgs in
run_meta TermElabM.run' do logInfo (← message (← `(qa.reply req28 round1)))

/--
info: tested: unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: none
-/
#guard_msgs in
run_meta TermElabM.run' do logInfo (← message (← `(qa.reply (.make (.pair .bot (.ofNat 7)) (.pair (.ofNat 0) (.ofNat 7))) round1)))

/-! A large number that the guard doesn't read. The command itself gives up here. -/

/--
info: proved: certified: no result at this input, by the rule guardProjAtom (tree guardProjAtom; every total output excluded)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
run_meta TermElabM.run' do logInfo (← message (← `(qa.replyAny (Request.any (.pair (.ofNat 0) big)) round1)) (compare := false))

/-! ## Wrong proofs -/

/-- Whether the kernel accepts a tree's theorem, and the steps, for this environment. -/
def accepts (env : Term) : TermElabM (List Bool) := do
  let statement ← mkAppM ``EnvTotal #[← environment env]
  let proofs : List Syntax := [← `(Trees.total (.cons (.pair (.number 3) (.number 5)) .nil)), ← `(total_cons (.pair (Total.ofNat 3) (Total.ofNat 5)) NegSettled.written_nil)]
  proofs.mapM fun p => do
    let proof ← elabTermAndSynthesize p none
    return (← NegShow.confirms { statement, proof }) matches .ok _

/-- info: [[true, true], [false, false], [false, false]] -/
#guard_msgs in
run_meta TermElabM.run' do
  logInfo m!"{← [← `(Env.cons (.pair three (.ofNat 5)) .nil), ← `(Env.cons (.pair three .bot) .nil), ← `(Env.cons (.pair (.ofNat 5) three) .nil)].mapM accepts}"

/-- info: 'Cleap.Bridge.M129Pairs.Trees.total' does not depend on any axioms -/
#guard_msgs in #print axioms Trees.total
/-- info: 'Cleap.Bridge.M129Pairs.total_cons' does not depend on any axioms -/
#guard_msgs in #print axioms total_cons

end Cleap.Tests.M129Tests
