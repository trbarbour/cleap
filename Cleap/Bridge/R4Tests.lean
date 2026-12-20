import Cleap.Bridge.M1Client
import Cleap.Bridge.E9Tests

/-!
# Cleap.Bridge.R4Tests: every supported selection; one route (step R4)

doc/TASK-R4.md; Fable's ruling 1 on R4 (`/mnt/project-files/r4/fable-ruling.md`).

* **T1 (R4.1, S1).** `second` (one public number after a private one) and `twoPub` (two public
  numbers, no private unknown) through both commands, at asymmetric inputs; the source with
  `twoPub`'s binders exchanged is another graph, differing at `(1, 3)`.
* **A1 (R4.2, S4).** Step M1's realisation (the hole binder `holeB N.L`) beside the selection route
  (`numB`): the decoders agree on typed admissible valuations (`Graph.holeB_numB_dec`), both read
  totals back, the realisers agree (`Graph.holeB_numB_set`); for `bounded`, the old query and the
  generated one have the same evidence on the domain and the same status at every request.
* **T2.** A malformed root: `⊥` under one decoder, a partial number under the other, outside the
  typed admissible domain, where A1 claims nothing.
* **T7 (S2, S3).** A duplicate name, an unknown name, no public binder: three messages.
-/

open Cleap.Std (N)
open KicsLean (Valuation)
open Cleap.Source (Val Total Derives Env)
open Cleap.Bridge.Graph (selGraph holeB numB iface)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M1Client

namespace Cleap.Bridge.R4Tests

/-! ## T1: the shapes step M1 refused, through both commands -/

@[logic] def second : N := let a : N := free; let x : N := free; atom!(a ≤ x) &> x

#guard_msgs (drop info) in
#logic_graph second public x
#guard_msgs (drop info) in
#logic_graph_sound second
#guard_msgs (drop info) in
#logic_graph_covers second
#guard_msgs (drop info) in
#logic_neg_table second rules [guardAtom, letFree, valueGuard]

/--
info: second.graph_iff : ∀ (x : Nat) (v : Val Source.Ty.nat),
  selGraph second.sel second.body (Val.ofNat x, ()) v ↔ ∃ a, a ≤ x ∧ v = Val.ofNat x
-/
#guard_msgs in
#check @second.graph_iff

@[logic] def twoPub : N := let x : N := free; let w : N := free; atom!(x ≤ w) &> w

#guard_msgs (drop info) in
#logic_graph twoPub public x w
#guard_msgs (drop info) in
#logic_graph_sound twoPub
#guard_msgs (drop info) in
#logic_graph_covers twoPub
#guard_msgs (drop info) in
#logic_neg_table twoPub rules [guardAtom, letFree, valueGuard]

/-- The source with the two binders exchanged. -/
@[logic] def twoPubS : N := let w : N := free; let x : N := free; atom!(x ≤ w) &> w

#guard_msgs (drop info) in
#logic_graph twoPubS public w x

def run2 : RunReport twoPub.ctx twoPub.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- At `(1, 3)` (`x = 1`, `w = 3`) `twoPub` has 3; the exchanged source (`w = 1`, `x = 3`) has
nothing: a swap is never silent. -/
theorem t1_swap : selGraph twoPub.sel twoPub.body (.ofNat 1, .ofNat 3, ()) (.ofNat 3) ∧
    ∀ v, ¬ selGraph twoPubS.sel twoPubS.body (.ofNat 1, .ofNat 3, ()) v := by
  refine ⟨(twoPub.graph_iff 1 3 (.ofNat 3)).mpr ⟨by decide, rfl⟩, fun v hv => ?_⟩
  have h := ((twoPubS.graph_iff 1 3 v).mp hv).1
  omega

/-- The negative side at the asymmetric inputs: at `(3, 1)` the guard fails (`guardAtom`); at
`(1, 3)` the value 2 is not certified. -/
theorem t1_replies :
    (twoPub.replyAny (Request.any (twoPub.input 3 1)) run2).outcome.status = .absent (.inl .guardAtom) ∧
    (twoPub.reply (Request.value (twoPub.input 1 3) (.ofNat 2)) run2).outcome.status = .noRule :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## A1: step M1's realisation beside the selection route -/

/-- Step M1's negative query for `bounded`, as its generator built it until step R4.2: one free
number at the public root, read by the hole binder. -/
noncomputable def oldBounded : NegQuery [.nat] .nat :=
  NegQuery.ofBinder
    { S := bounded.ctx, X := iface bounded.pub,
      env := fun _ σ => Env.cons ((holeB Cleap.Std.N.L (a := .nat) bounded.pub).dec σ) Env.nil,
      envReads := Cleap.Bridge.Graph.envReads_real
        (Cleap.Bridge.PairEnvKit.Real.free (α := Cleap.Std.N.L) Cleap.Bridge.PairEnvKit.Real.nil
          bounded.pub) (by decide),
      body := bounded.body,
      real := Cleap.Bridge.PairEnvKit.Real.free (α := Cleap.Std.N.L) Cleap.Bridge.PairEnvKit.Real.nil
        bounded.pub,
      real_typed := by decide, real_nodup := by decide, env_real := fun _ => rfl,
      b := holeB Cleap.Std.N.L (a := .nat) bounded.pub, env_dec := fun _ => rfl,
      typed := bounded.pubTyped,
      exhaustive := some ⟨Cleap.Bridge.Graph.holeB_exhaustive Cleap.Std.N.L bounded.pub⟩ }

/-- The two environments agree on the domain (A1 (i)). -/
theorem a1_env (ρ : Valuation) (hρ : oldBounded.dom ρ) :
    oldBounded.env 0 ρ = bounded.negQuery.env 0 ρ :=
  congrArg (Env.cons · Env.nil) (Cleap.Bridge.Graph.holeB_numB_dec bounded.pubTyped hρ.1)

/-- The same declared evidence on the domain (A1 (iv)). -/
theorem a1_tableEv {ρ : Valuation} (hρ : oldBounded.dom ρ) (v : Val .nat) :
    oldBounded.tableEv Cleap.Bridge.ValRule.libAV bounded.negTable ρ v ↔
      bounded.negQuery.tableEv Cleap.Bridge.ValRule.libAV bounded.negTable ρ v :=
  tableEv_congr bounded.negTable oldBounded bounded.negQuery rfl a1_env hρ v

/-- The same status at every value request and every absence request (A1 (iv)). -/
theorem a1_status (req : Request bounded.negQuery.body) (areq : AnyRequest bounded.negQuery.body) :
    (bounded.reply req full).outcome.status =
      (reply bounded.negChecker oldBounded bounded.negTable req full).outcome.status ∧
    (bounded.replyAny areq full).outcome.status =
      (replyAny bounded.negChecker oldBounded bounded.negTable areq full).outcome.status :=
  ⟨reply_status_eq _ _ bounded.negQuery oldBounded rfl rfl req full full,
   replyAny_status_eq _ _ bounded.negQuery oldBounded rfl rfl areq full full⟩

/-! ## T2: a malformed root, outside the domain -/

/-- A valuation whose root holds a successor of a term that is no number. -/
def bad : Valuation := Valuation.ofRoots fun _ => .app 1 [.app 7 []]

/-- The two decoders differ there. -/
example : (holeB Cleap.Std.N.L (a := .nat) [0]).dec bad = .bot := by decide +kernel
example : (numB [0]).dec bad = .succ .bot := by decide +kernel

/-- It is not admissible in `bounded`'s context, so A1 claims nothing there. -/
example : ¬ KicsLean.Admissible bounded.ctx bad := fun h => by
  obtain ⟨m, hm⟩ := Cleap.Bridge.Graph.numeral_of_admissible bounded.pubTyped h
  have h' : (KicsLean.GTerm.app 1 [.app 7 []]) = Cleap.Std.gn m := hm
  rcases m with _ | _ | k <;> simp [Cleap.Std.gn] at h'

/-! ## T7: names -/

@[logic] def pq : N := let x : N := free; let y : N := free; atom!(x ≤ y) &> y

/--
error: #logic_graph: `x` is named twice as public
-/
#guard_msgs in
#logic_graph pq public x x

/--
error: #logic_graph: `z` is not a leading unknown of `Cleap.Bridge.R4Tests.pq` (a binder `let z := free` before anything else); its leading unknowns are [x,
 y]
-/
#guard_msgs in
#logic_graph pq public z

/--
error: #logic_graph: name the public binders: `#logic_graph Cleap.Bridge.R4Tests.pq public x …`, each one of the leading unknowns [x,
 y] (position decides nothing); a request with no public binder is a closed request, which this command does not serve
-/
#guard_msgs in
#logic_graph pq

end Cleap.Bridge.R4Tests
