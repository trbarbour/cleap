import Cleap.Bridge.M217Quick
import Cleap.Tests.M211Tests

/-!
# Cleap.Tests.M217Tests: the second reading at a lower price (steps M217 and M217A)

doc/TASK-LEAN-AFTER-1635.md M217; doc/reports/REPORT-M217.md, doc/reports/REPORT-M217A.md. The queries are step M211's, and `M211Tests` has the command's replies to them.
-/

open Lean Meta Elab
open Cleap.Source (Ctx Ty Tm Var)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M178Ways (ways)
open Cleap.Bridge.M202Front (front front_iff)
open Cleap.Bridge.M217Quick
open Cleap.Tests.M211Tests

namespace Cleap.Tests.M217Tests

/-! ## The names that the move looks at -/

/-- A name without anything to move is left where it is, also one that the query needs. -/
example : front (Γ := []) (.let_ .free (.let_ (.succ (.var .here)) (.var .here)) : Tm [] .nat) = .let_ .free (.let_ (.succ (.var .here)) (.var .here)) := rfl

/-- So the kernel isn't asked whether the query needs it: this holds for every `body`. -/
example {Γ : Ctx} {a b : Ty} (x : Var Γ b) (body : Tm (b :: Γ) a) : front (.let_ (.var x) body) = .let_ (.var x) (front body) := rfl

/-- An unknown before the value comes out, where the query needs the name, and stays where it doesn't. -/
example : front (Γ := []) (.let_ (.let_ .free (.succ (.var .here))) (.var .here) : Tm [] .nat) = .let_ .free (.let_ (.succ (.var .here)) (.var .here)) := rfl
example : front (Γ := []) (.let_ (.let_ .free (.succ (.var .here))) .nzero : Tm [] .nat) = .let_ (.let_ .free (.succ (.var .here))) .nzero := rfl

/-! ## Whether it can help

In `sometimes` the alternative with a `match` can't be read, and the other one can. `lazyBeside` has a guard that may not be moved, and can be read all the same. -/

/-- What `could` says of each alternative, with the inputs known. -/
def hopes {Γ : Ctx} {a : Ty} (e : Tm Γ a) : List Bool := (ways e).map (could (Γ.map fun _ => some ()))

example : [twice.negQuery, hidden.negQuery, team.negQuery, one.negQuery, lazy.negQuery, lazyBeside.negQuery, apart.negQuery].all (fun q => (hopes q.body).all id) = true := by decide +kernel
example : hopes sometimes.negQuery.body = [false, true] ∧ hopes only.negQuery.body = [false] := by decide +kernel

/-! **A sum that has a `match` in a name that it doesn't use can be read**, and not where it uses it. -/

/-- `let m := match b with …; y + y`, or `m + y` where `used`. `y` is the input. -/
def beside (used : Bool) : Tm [.nat] .nat :=
  .let_ (.caseNat (.var .here) .nzero (.var .here)) (.recNat (if used then .var .here else .var (.there .here)) (.var (.there .here)) (.succ (.var .here)))

example : could [some ()] (beside false) = true ∧ could [some ()] (beside true) = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M202Front.front_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms front_iff
/-- info: 'Cleap.Bridge.M217Quick.read_could' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms read_could

end Cleap.Tests.M217Tests
