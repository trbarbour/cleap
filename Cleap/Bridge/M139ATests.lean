import Cleap.Bridge.M19Confirm
import Cleap.Bridge.M98Client

/-!
# Cleap.Bridge.M139ATests: after a stopped check, `#logic_neg_confirm` names a reason only with the kernel's proof (step M139A)

doc/reports/REPORT-M139A.md. Tim decided this on 27 December 2026. `M128ATests` has the other cases of a stopped check. Everything runs under Lean's usual limits unless an option says otherwise.
-/

open Cleap.Source (Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Client
open Lean Meta Elab

namespace Cleap.Bridge.M139ATests

/-- Right evidence for `boxes` where the public number divided by 2,000, upwards, is `c`. Wrong elsewhere. -/
def by_ (c : Int) : Derivation :=
  ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], c)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * c - 1999)⟩], .line 1⟩
/-- `n`, as a computation that the kernel does and `Meta` can't. -/
abbrev slow (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ n => n + 1) n

/-! ## The command -/

/- **The kernel's check stops at a thousand million, and its proof of the reason doesn't.** -/
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 500001
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 1000000001)) runBoxes) by (.guards (by_ 1)) as r
/--
error: #logic_neg_confirm: The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.
(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 1000000001)) runBoxes) by (.guards (by_ 500001)) as r
/- A request about one value, with its equation. -/
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [0, 0, 1] with the constant -20001
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (oddSame.reply (Request.make oddSame.input (.ofNat 20001) ((isTotal_iff _).mpr (.ofNat 20001))) runSame) by (.value ⟨[⟨.sum [(1, .row 2)], ([0, 0, 0], 7)⟩], .line 0⟩) as r
/- Nothing is left behind. -/
/--
error: Unknown identifier `boxes.r`
-/
#guard_msgs in
#check boxes.r

/-! ## The proof -/

/-- Whether the kernel proves the reason `why` against the evidence, and whether the environment has more constants afterwards. -/
def ask (k : Term) (w : Term) (why : Refusal) (token? : Option IO.CancelToken := none) (depth? : Option Nat := none) : TermElabM String := do
  let r ← M19Confirm.readAsked (← `((boxes.replyAny (Request.any (boxes.input 5 $k)) runBoxes)))
  let w ← instantiateMVars (← Term.elabTermEnsuringType w (mkConst ``Evidence))
  let before := (← getEnv).constants.map₂.toList.length
  -- `try … catch` of `MetaM` doesn't catch an interruption, so this looks at the step's own result.
  let c ← readThe Core.Context
  let s ← getThe Core.State
  let x := do
    let proved ← M19Confirm.proves r w why
    return (proved, (← getEnv).constants.map₂.toList.length == before)
  match ← ((x.run' {} {}) { c with cancelTk? := token?, maxRecDepth := depth?.getD c.maxRecDepth } |>.run' s).toBaseIO with
  | .ok (proved, clean) => return (if proved then "proved" else "not proved") ++ (if clean then "" else ", and something is left")
  | .error e => if e.isInterrupt then return "interrupted" else e.toMessageData.toString

/-- That line 0 says something else than the row `[1, 1, -1]` with the constant `k`. -/
def differs (k : Int) : Refusal := .derivation (.line 0 (.differs ([1, 1, -1], k)))

/- **A stale reason.** Right evidence has none, and wrong evidence has one of its own. -/
/--
info: the reason of this evidence: proved
of an earlier attempt: not proved
against right evidence: not proved
of another kind: not proved
-/
#guard_msgs in
#eval show TermElabM Unit from do logInfo m!"the reason of this evidence: {← ask (← `(5001)) (← `(.guards (by_ 1))) (differs 3)}
of an earlier attempt: {← ask (← `(5001)) (← `(.guards (by_ 1))) (differs 7)}
against right evidence: {← ask (← `(5001)) (← `(.guards (by_ 3))) (differs 7)}
of another kind: {← ask (← `(5001)) (← `(.guards (by_ 1))) .fails}"

/- **The proof stops by itself**, at the kernel's heartbeats, at `Meta`'s depth, or because the number can't be read. That isn't a refusal. -/
/--
info: heartbeats: not proved
depth: not proved
a computed number: not proved
-/
#guard_msgs in
#eval show TermElabM Unit from do
  let (k, w) := (← `(5001), ← `(.guards (by_ 1)))
  let beats ← withOptions (maxHeartbeats.set · 1) (ask k w (differs 3))
  let depth ← ask k w (differs 3) (depth? := some 3)
  logInfo m!"heartbeats: {beats}\ndepth: {depth}\na computed number: {← ask (← `((slow 5001))) w (differs 3)}"

/- Evidence that isn't a derivation, and evidence of the wrong scope: the kernel computes the whole refusal. Where it reads no public number, a large one doesn't matter. -/
/--
info: too few multipliers: proved
about one value: proved
-/
#guard_msgs in
#eval show TermElabM Unit from do logInfo m!"too few multipliers: {← ask (← `(1)) (← `(.rule (.inl (.freeN 3 [0, 1])))) (.length 3 2)}
about one value: {← ask (← `((slow 5001))) (← `(.value (by_ 1))) .oneValue}"

/- An interruption is thrown on. -/
/--
info: interrupted
-/
#guard_msgs in
#eval show TermElabM Unit from do
  let token ← IO.CancelToken.new
  token.set
  logInfo m!"{← ask (← `(5001)) (← `(.guards (by_ 1))) (differs 3) token}"

end Cleap.Bridge.M139ATests
