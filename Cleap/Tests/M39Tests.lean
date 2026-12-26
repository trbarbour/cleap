import Cleap.Bridge.M39When
import Cleap.Bridge.M1Client
import Cleap.Bridge.M7Max
import Cleap.Bridge.M13Client
import Cleap.Bridge.M21Client

/-!
# Cleap.Tests.M39Tests: a finder before or after today's command, on small requests (step M39)

doc/TASK-LEAN-AFTER-625.md M39; doc/reports/REPORT-M39.md. Lean's kernel runs the finder and the command's search itself here, with the limits of `scripts/m39`.
-/

open Cleap.Source (Val Total)
open Cleap.Bridge
open Cleap.Bridge.AbsCases (natCtx)
open Cleap.Bridge.NegTable (Table)
open Cleap.Bridge.ValRule (libXV libXVChecker)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M33First
open Cleap.Bridge.M39When

namespace Cleap.Tests.M39Tests

def limits : M30Bound.Limits := ⟨8, 1000, 60⟩

def rules : Table libXV.Root := ⟨[.inl .guardAtom, .inl .letFree, .inr .guardsClash, .inl .freeN], by decide⟩

/-- The kind of a reply, and private numbers where it has them. -/
inductive Shown where
  | certificate | derivation | numbers (us : List Nat) | result | miss (why : List Miss)
  deriving DecidableEq

def shown {Γ : Source.Ctx} {a : Source.Ty} {ρ : Source.Env Γ} {e : Source.Tm Γ a} {q : Ask a} : Reply ρ e q → Shown
  | .no (.cert _) _ => .certificate
  | .no (.derivation _) _ => .derivation
  | .yes us _ => .numbers us
  | .result _ => .result
  | .miss ws => .miss ws

/-- Today's command, the finder after it, and the finder before it, for any result. -/
def three (n : Nat) (s : Guards) : List Shown :=
  [shown (table (Γ := []) libXVChecker rules Source.Env.nil (query n s) .any), shown (after (Γ := []) limits true libXVChecker rules Source.Env.nil (query n s) .any),
    shown (first (Γ := []) limits true libXVChecker rules Source.Env.nil (query n s) .any)]

/-! ## What stays and what changes -/

/-- `b + 1 ≤ a`, `c + 1 ≤ b` and `a ≤ c`. -/
def ring : Guards := [([-1, 1, 0], 1), ([0, -1, 1], 1), ([1, 0, -1], 0)]

/-- **Where both find something, the finder before the command changes the evidence**, and after it nothing changes. -/
theorem another_evidence : three 3 ring = [.certificate, .certificate, .derivation] := by decide +kernel

/-- `2a - 3b + 1 ≤ 0`, the generated system `narrow:52`: both `a = 0` and `a = 1` are results. -/
def two : Guards := [([2, -3], 1)]

/-- **And it can change the result that is shown.** Both plans say yes. Today's shows 0, with `b = 1`, and the finder's point is `a = 1`, `b = 1`. -/
theorem another_result : (LineMember.anySource (Γ := []) (query 2 two) Source.Env.nil).map (·.v.num?) = some (some 0) ∧
    three 2 two = [.result, .result, .numbers [1, 1]] ∧ (AnyWitness.valueAt? [1, 1] .nil (query 2 two)).map (·.num?) = some (some 1) := by decide +kernel

/-- The generated system `narrow:781`. -/
def openToday : Guards := [([1, -2, -1, 0], 9), ([-1, 2, -3, 2], 4), ([2, 2, 2, -1], -5), ([0, -2, 0, -1], 0)]

/-- **Where today's command finds nothing**, both places add the same answer. -/
theorem new_answer : three 4 openToday = [.miss [.table false], .derivation, .derivation] := by decide +kernel

/-! ## What the finder isn't asked -/

/-- **Not eligible:** an undefined input, a term with choices, and a request for a list or with an answer of its own. The first two are requests of the checked-in clients. -/
theorem not_asked : eligible (Γ := [.nat]) true (Val.bot : Val .nat) M1Client.bounded.negQuery.body .any = false ∧
    eligible true (M7Max.maxF.input 3 3) M7Max.maxF.negQuery.body .any = false ∧ eligible (Γ := []) false Source.Env.nil (query 3 ring) .any = false ∧
    eligible (Γ := []) true Source.Env.nil (query 3 ring) .any = true := by decide +kernel

/-- **Hints of a query don't matter to the finder.** `round3H` answers by its hint today, and the finder needs none. -/
theorem without_hints : (tried limits true M13Client.round3H.input M13Client.round3H.negQuery.body .any).answer = some false := by decide +kernel

/-! ## A cost that no limit bounds -/

/-- **One rounding step of the finder makes a list as long as the largest coefficient**, before any limit is looked at: here for one fact `c · a + k ≤ 0`. So an
eligible request also needs a bound on its numbers (REPORT-M39, section 5). -/
theorem cuts_length (s : M23Round.Src) (c : Nat) (k : Int) : (M30Bound.cuts [(s, ([(c : Int)], k))]).length = c - 1 := by
  simp [M30Bound.cuts]

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M39When.inTurn_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms inTurn_head
/-- info: 'Cleap.Bridge.M39When.inTurn_skipped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms inTurn_skipped
/-- info: 'Cleap.Bridge.M39When.after_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms after_same
/-- info: 'Cleap.Bridge.M39When.first_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms first_after
/-- info: 'Cleap.Bridge.M39When.first_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms first_keeps
/-- info: 'Cleap.Bridge.M39When.first_unasked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms first_unasked
/-- info: 'Cleap.Bridge.M39When.eligible_defined' depends on axioms: [propext] -/
#guard_msgs in
#print axioms eligible_defined
/-- info: 'Cleap.Bridge.M39When.point_eligible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms point_eligible
/-- info: 'Cleap.Tests.M39Tests.another_evidence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms another_evidence
/-- info: 'Cleap.Tests.M39Tests.another_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms another_result
/-- info: 'Cleap.Tests.M39Tests.new_answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms new_answer
/-- info: 'Cleap.Tests.M39Tests.not_asked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms not_asked
/-- info: 'Cleap.Tests.M39Tests.without_hints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms without_hints
/-- info: 'Cleap.Tests.M39Tests.cuts_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cuts_length

end Cleap.Tests.M39Tests
