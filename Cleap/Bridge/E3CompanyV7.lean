import Cleap.Bridge.E3Isolation
import Cleap.Tests.Audit
import Cleap.Tests.CapabilityRecordChecked
import Cleap.Tests.AuditCycle
import Cleap.Tests.BodyUses
import Cleap.Tests.E7Shape
import Cleap.Tests.E7ShapeInst
import Cleap.Tests.E7ShapeGen
import Cleap.Tests.Operators
import Cleap.Tests.OpenAnswer
import Cleap.Tests.SortedAnswers
import Cleap.Tests.ScopedProducts
import Cleap.Tests.ScopedConservation
import Cleap.Tests.SumTo
import Cleap.Tests.Fairness
import Cleap.Tests.Cost
import Cleap.Tests.Solver
import Cleap.Tests.Exhibits
import Cleap.Tests.Constrained
import Cleap.Tests.ExactStore
import Cleap.Tests.Capsule
import Cleap.Tests.CapsuleCount
import Cleap.Tests.CountDerivations
import Cleap.Tests.TraceCount
import Cleap.Tests.TraceReader
import Cleap.Tests.GeneratedTrace
import Cleap.Tests.BagObserve
import Cleap.Tests.M19Tests
import Cleap.Tests.REP16Cases
import Cleap.Tests.REP16Needed
import Cleap.Tests.REP2Labels
import Cleap.Tests.REP2Follows
import Cleap.Tests.REP3Boundary
import Cleap.Tests.REP3Projection
import Cleap.Tests.REP6Match
import Cleap.Tests.REP10Branch
import Cleap.Tests.REP13Rename
import Cleap.Tests.REP15Cond
import Cleap.Tests.REP14Cases
import Cleap.Tests.REP19Label
import Cleap.Tests.REP22Alias
import Cleap.Tests.REP23Separate
import Cleap.Tests.REP24Worlds
import Cleap.Tests.REP25Rename
import Cleap.Tests.REP4Map
import Cleap.Tests.REP4Store
import Cleap.Tests.REP18Open
import Cleap.Tests.REP21Calls
import Cleap.Tests.REP27Env
import Cleap.Tests.REP28Guards
import Cleap.Tests.REP29Three
import Cleap.Tests.REP33Separate
import Cleap.Tests.REP32Three
import Cleap.Tests.REP31Links
import Cleap.Tests.REP5Calibration
import Cleap.Tests.REP5Independent
import Cleap.Tests.REP5Regressions
import Cleap.Tests.REP7Read
import Cleap.Tests.REP7Refused
import Cleap.Tests.REP8Read
import Cleap.Tests.REP8Refused
import Cleap.Tests.REP9Independent
import Cleap.Tests.REP9Sequences
import Cleap.Tests.REP11Queries
import Cleap.Tests.REP11Witnesses
import Cleap.Tests.REP20Mix
import Cleap.Tests.REP26Five
import Cleap.Tests.REP30Origin
import Cleap.Tests.REP34Five
import Cleap.Tests.REP34Registration
import Cleap.Tests.REP12Sites
import Cleap.Tests.REP17Constructor
import Cleap.Tests.Parallel
import Cleap.Tests.Capability
import Cleap.Tests.Precondition
import Cleap.Tests.RigidInstances
import Cleap.Tests.Grounding
import Cleap.Tests.Branch
import Cleap.Tests.Prune
import Cleap.Tests.Rounds
import Cleap.Tests.ParPrune
import Cleap.Tests.AtomSurface
import Cleap.Tests.ParallelTasks
import Cleap.Tests.ResourceContracts
import Cleap.Tests.ReservePolicy
import Cleap.Tests.SolverProgress
import Cleap.Tests.LocalDiscovery
import Cleap.Tests.IndexedRounds
import Cleap.Tests.RunTheorem
import Cleap.Tests.RunGenerated
import Cleap.Tests.StoreBuilt
import Cleap.Tests.Derive
import Cleap.Tests.EmptyLog
import Cleap.Tests.S5Evidence
import Cleap.Tests.S5Legal
import Cleap.Tests.S5Keys
import Cleap.Tests.I15Client
import Cleap.Tests.I18Client
import Cleap.Tests.I18Run
import Cleap.Tests.I20Client
import Cleap.Tests.I20Run
import Cleap.Tests.I22Client
import Cleap.Tests.I22Run
import Cleap.Tests.I24Registration
import Cleap.Tests.I25Binding
import Cleap.Tests.I25Walk
import Cleap.Tests.I26FlatTests
import Cleap.Tests.I31WalkTests
import Cleap.Tests.IntervalCloser
import Cleap.Tests.IntervalRefine
import Cleap.Tests.K7Rounds
import Cleap.Tests.AltBound
import Cleap.Tests.DeliveryPolicy
import Cleap.Tests.Prediction
import Cleap.Tests.Counters
import Cleap.Tests.ProdP4
import Cleap.Tests.ProdP5
import Cleap.Tests.Negation
import Cleap.Tests.NegProjection
import Cleap.Bridge.AtomPairedGen
import Cleap.Bridge.OpenPaired
import Cleap.Bridge.CheckedPaired
import Cleap.Bridge.PairCheckedEx
import Cleap.Bridge.PairRecGen
import Cleap.Bridge.V2Regressions
import Cleap.Bridge.PairGenReg
import Cleap.Bridge.ClaimsTests
import Cleap.Bridge.B6Tests
import Cleap.Bridge.V7Tests
import Cleap.Bridge.P6Client

/-!
# Cleap.Bridge.E3CompanyV7: step V7's client among unrelated examples (step E3.4, test C4)

doc/TASK-E3.md C4. Written by `scripts/gen-e3-company.py`; don't edit by hand. The source of
`Cleap.Bridge.V7Client`, with its namespace renamed under `Cleap.Bridge.E3Company`, is elaborated again
here, where the examples and regressions listed in the imports are in scope (every module of the
test tree as `CleapTests` lists it, without the fixtures, the pairing examples, and modules that register claims). After the
copy, `#e3_check` compares its census (`Cleap.Bridge.E3Census`: the hash of each type, the
instances named, the axioms) with the original's, recorded in `Cleap.Bridge.E3Isolation`. The
copy's pinned messages are the original's with the names renamed.
-/

section

-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Step V7.3, V7.4: plain unary recursion, and a second fresh client (doc/TASK-V7.md)

A module that imports what step V5's client imports (`Cleap.Meta.PairGen`, nothing else). It
defines `six : N → N` by plain recursion, with no fixed parameter, and the query `six free`; the
generator pairs it and the claims generator gives `sixQ.correct` (L5, M5). No dummy argument
appears in the source term the reader shows or in the target (M6). The source observations are the
multiples of six (L6). Two or more fixed parameters and a parameter that changes in the recursive
call stay outside the table, each refused by name (M4, W8).
-/

open Cleap.Source (Tm Val Obs Derives Total Iter Le)
open Cleap.Std (N)
open Cleap.Std.N

namespace Cleap.Bridge.E3Company.V7Client

/-! ## L5: a unary recursion and its query -/

/-- Six times a number, by recursion with no fixed parameter. -/
@[logic] def six : N → N
  | .zero => .zero
  | .succ n => N.succ (N.succ (N.succ (N.succ (N.succ (N.succ (six n))))))

/-- The query: `6 * free`. -/
@[logic] def sixQ : N := let x : N := free; six x

/--
info: Cleap.Bridge.E3Company.V7Client.sixQ.cmpF: 29 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×3, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairComplete.Cmp.var ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×1, Cleap.Bridge.PairComplete.Supp.zero ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×6, Cleap.Bridge.PairComplete.Supp.succ ×6, KicsLean.N.L.Approx.succ ×6
Cleap.Bridge.E3Company.V7Client.sixQ.snd: 12 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.var ×2, Cleap.Bridge.PairSound.Snd.nzero ×1, Cleap.Bridge.PairSound.Snd.succ ×6
reference forms: [Cleap.Bridge.E3Company.V7Client.six.toRef_rec]
-/
#guard_msgs in
#logic_pairing sixQ

/--
info: #logic_derive_claims Cleap.Bridge.E3Company.V7Client.sixQ at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.E3Company.V7Client.sixQ.certified: added, registered as `certified`
  Cleap.Bridge.E3Company.V7Client.sixQ.sound: added, registered as `sound`
  Cleap.Bridge.E3Company.V7Client.sixQ.covered: added, registered as `covered`
  Cleap.Bridge.E3Company.V7Client.sixQ.correct: added
-/
#guard_msgs in
#logic_derive_claims sixQ

/-- **L5.** The generated correctness claim, at its type. -/
example : Cleap.Bridge.Correct sixQ.ctx Cleap.Bridge.defaultSchedule (source% sixQ)
    Cleap.Bridge.scalarView sixQ.L := sixQ.correct

/-! ## M6: no extra argument -/

/-- The step of the source recursion: six successors of its result. -/
abbrev step6 {Γ : Cleap.Source.Ctx} : Tm (.nat :: .nat :: Γ) .nat :=
  .succ (.succ (.succ (.succ (.succ (.succ (.var .here))))))

/-- The term the reader shows: one unknown, one recursion on it, no fixed parameter. -/
abbrev sixTerm : Tm [] .nat := .let_ .free (.recNat (.var .here) .nzero step6)

/-- **M6, source.** -/
theorem sixQ_reads : source% sixQ = sixTerm := rfl

/-- **M6, target.** The reference form of `six` takes the fuel and the scrutinee only. -/
example : ∀ (n : Nat) (x : N.L), (six.L n x).toRef =
    Cleap.Bridge.PairRec.recL (fun _ => KicsLean.N.L.zero)
      (fun _ _ q => q.succ.succ.succ.succ.succ.succ) n x.toRef := six.toRef_rec

/-! ## L6: the observations are the multiples of six -/

/-- The recursor with `six`'s step and a total result: the argument is the numeral `a`, the zero
branch derives the numeral `b`, and the result is `b + 6 * a`. -/
theorem iter_six_total {Γ : Cleap.Source.Ctx} {ρ : Cleap.Source.Env Γ} {z : Tm Γ .nat}
    {n v : Val .nat} (h : Iter ρ z step6 n v) (ht : Total v) :
    ∃ a b, n = Val.ofNat a ∧ Derives ρ z (Val.ofNat b) ∧ v = Val.ofNat (b + 6 * a) := by
  induction h with
  | bot => exact absurd rfl ht.ne_bot
  | zero hz =>
    obtain ⟨b, rfl⟩ := ht.exists_ofNat
    exact ⟨0, b, rfl, hz, rfl⟩
  | succ _ hf ih =>
    obtain ⟨w₁, rfl, t₁, h₁⟩ := Cleap.Source.Unknowns.succ_total ht hf
    obtain ⟨w₂, rfl, t₂, h₂⟩ := Cleap.Source.Unknowns.succ_total t₁ h₁
    obtain ⟨w₃, rfl, t₃, h₃⟩ := Cleap.Source.Unknowns.succ_total t₂ h₂
    obtain ⟨w₄, rfl, t₄, h₄⟩ := Cleap.Source.Unknowns.succ_total t₃ h₃
    obtain ⟨w₅, rfl, t₅, h₅⟩ := Cleap.Source.Unknowns.succ_total t₄ h₄
    obtain ⟨w₆, rfl, t₆, h₆⟩ := Cleap.Source.Unknowns.succ_total t₅ h₅
    obtain rfl := Cleap.Source.Unknowns.v0_total t₆ h₆
    obtain ⟨a, b, rfl, hb, rfl⟩ := ih t₆
    exact ⟨a + 1, b, rfl, hb, by rw [Nat.mul_succ, ← Nat.add_assoc]; rfl⟩

/-- The recursor with `six`'s step at a numeral. -/
theorem iter_six_of {Γ : Cleap.Source.Ctx} {ρ : Cleap.Source.Env Γ} {z : Tm Γ .nat} {b : Nat}
    (hb : Derives ρ z (Val.ofNat b)) : ∀ a, Iter ρ z step6 (Val.ofNat a) (Val.ofNat (b + 6 * a))
  | 0 => .zero hb
  | a + 1 => by
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact .succ (iter_six_of hb a)
      (.succ (.succ (.succ (.succ (.succ (.succ (Cleap.Source.Unknowns.var_self _)))))))

/-- **L6.** The reader's term observes exactly the multiples of six. -/
theorem sixTerm_obs (v : Val .nat) : Obs sixTerm v ↔ ∃ m, v = Val.ofNat (6 * m) := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, -, h⟩ := Derives.let_iff.mp h
    obtain ⟨n, -, hi⟩ := Derives.recNat_iff.mp h
    obtain ⟨a, b, -, hb, rfl⟩ := iter_six_total hi ht
    obtain rfl : b = 0 := Cleap.Source.Val.ofNat_injective
      ((Total.ofNat b).le_eq (Derives.nzero_iff.mp hb))
    exact ⟨a, by rw [Nat.zero_add]⟩
  · rintro ⟨m, rfl⟩
    refine ⟨Total.ofNat _, .let_ (u := Val.ofNat m) .free
      (Derives.recNat_iff.mpr ⟨_, Cleap.Source.Unknowns.var_self _, ?_⟩)⟩
    have := iter_six_of (ρ := .cons (Val.ofNat m) .nil) (z := .nzero) (b := 0) .nzero m
    rwa [Nat.zero_add] at this

/-- **L6 for the query.** -/
theorem sixQ_obs (v : Val .nat) : Obs (source% sixQ) v ↔ ∃ m, v = Val.ofNat (6 * m) :=
  sixTerm_obs v

/-! ## M4: what stays outside the table -/

/-- Two fixed parameters. -/
@[logic] def add3 : N → N → N → N
  | .zero, y, _ => y
  | .succ x, y, z => N.succ (add3 x y z)

@[logic] def add3Q : N := let x : N := free; add3 x N.zero N.zero

/--
error: #logic_pairing: `Cleap.Bridge.E3Company.V7Client.add3.L` is not a generated recursion with at most one fixed parameter (two or more are outside the table, step V7 W8), nor a match on one number whose alternatives are `0` and `succ p`, or `0`, `succ 0` and `succ (succ w)`, with numbers as results
-/
#guard_msgs in
#logic_pairing add3Q

/-- A parameter that changes in the recursive call. -/
@[logic] def shift : N → N → N
  | .zero, y => y
  | .succ x, y => shift x (N.succ y)

@[logic] def shiftQ : N := let x : N := free; shift x N.zero

/--
error: source%: the recursive call must be on the predecessor, with the other parameters unchanged
  LogicSkel.Cleap.Bridge.E3Company.V7Client.shift p a.succ
-/
#guard_msgs in
#logic_pairing shiftQ

/-! ## M7: axioms -/

/--
info: 'Cleap.Bridge.E3Company.V7Client.sixQ.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sixQ.correct

/--
info: 'Cleap.Bridge.E3Company.V7Client.sixTerm_obs' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms sixTerm_obs

end Cleap.Bridge.E3Company.V7Client

end

/-- info: E3 census under Cleap.Bridge.E3Company.V7Client: 203 declarations, as recorded in Cleap.Bridge.E3Isolation.v7 -/
#guard_msgs in
#e3_check Cleap.Bridge.E3Isolation.v7 in Cleap.Bridge.E3Company.V7Client
