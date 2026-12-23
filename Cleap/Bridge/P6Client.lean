import Cleap.Bridge.Statement
import Cleap.Tests.ProdP5

/-!
# Step P6.4: a generic client of the claims, with no `Completes` in scope

doc/TASK-P6.md G5, G6, I6; J1, J9. A section over an abstract lifted type with scoped simulation
(`Simulates`), typing (`TermTyping`) and the branch interface (`BranchTerm`) and nothing else:
neither `Agrees` nor `Completes` is a variable here, and no instance of either exists for an
abstract type. From goodness and typing alone it gets certification, source soundness and
coverage from a derivation, and assembles correctness: so the claims no longer assume
`Completes`, and a type such as a pair, which has no `Completes` instance (step P4), is not kept
from them by its instances (J9: the branch search for pair programs is not claimed here).

* **G5.** `certified`, `sourceSound`, `covered_of_derivation`, `correct`, over the section's
  instances.
* **The dependency walk.** `#reaches` follows every constant the kernel term of a declaration
  uses, with no boundary: the claim theorems (and the branch search's certification) reach neither
  `KicsLean.Completes` nor `KicsLean.Agrees`.
* **G6.** Step P4's counterexample kept (`Cleap.Tests.ProdP5`): the untyped existence fails for
  the good, typed pair, and the typed lemma holds.
* **I6.** The public theorems whose statements still assume `Completes`, by module, pinned:
  each has the untyped conclusion (the binding-only search of steps 2c to R1, its transport and
  its bridges); see `doc/reports/REPORT-P6.md` §1, I6.
-/

namespace Cleap.Bridge.P6Client

open Lean Meta Elab Command
open KicsLean
open Cleap.Source (Obs Val Ty Tm)

/-! ## G5: the claims for an abstract type -/

section Generic

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β] [TermTyping α β]
  [BranchTerm α β]

/-- **G5, certification** from goodness and typing. -/
theorem certified {S : TypingCtx} {P : Program α} (hG : ∀ n, Simulates.Good [] (P n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P n Supply.root)) : Certified S P :=
  Certified.of_good_typed hG ht

/-- **G5, source soundness** from goodness, typing and the joint meaning's soundness. -/
theorem sourceSound {a : Ty} {S : TypingCtx} {e : Tm [] a} {view : Valuation → β → Option (Val a)}
    {P : Program α} (hG : ∀ n, Simulates.Good [] (P n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (hs : ∀ n σ b v, Coherent σ → WellTypedValuation S σ →
      BranchTerm.semA σ (P n Supply.root) = .value b → view σ b = some v → Obs e v) :
    SourceSound S e view P :=
  SourceSound.of_semA hG ht hs

/-- **G5, correctness** assembled from the three claims. -/
theorem correct {a : Ty} {S : TypingCtx} {sch : ISchedule} {e : Tm [] a}
    {view : Valuation → β → Option (Val a)} {P : Program α}
    (hG : ∀ n, Simulates.Good [] (P n Supply.root)) (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (hs : SourceSound S e view P) (hv : Covered S sch e view P) : Correct S sch e view P :=
  Correct.of_claims (certified hG ht) hs hv

end Generic

section GenericDerivation

variable {α β : Type} [NonDet α] [Normalize α] [ApproxOrder α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] [LawfulBProbe α]

/-- **G5, coverage of an observation** from a derivation of it, goodness, typing and a branching
bound. -/
theorem covered_of_derivation {a : Ty} (S : TypingCtx)
    (closer : List Linear.Atom → Option Linear.Comb) (P : Refining α)
    (hG : ∀ n, Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root)) {view : Valuation → β → Option (Val a)}
    {v : Val a} {n : Nat} {σ : Valuation} {A d : Nat}
    (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A) {br : Branch} {t : α}
    (hD : JDerivation S (P.run n Supply.root) σ d br t) {w : β} (hI : Instance σ t w)
    (hw : view σ w = some v) : CoversObs S (refSchedule closer) P.run view v :=
  coversObs_of_derivation S closer P hG ht hA hD hI hw

end GenericDerivation

/--
error: failed to synthesize instance of type class
  Completes α β

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
/-- No `Completes` for an abstract type with the section's instances, even given `Agrees`. -/
example {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β] [TermTyping α β]
    [BranchTerm α β] [Agrees α β] : Completes α β := inferInstance

/-! ## The dependency walk -/

/-- Whether the kernel terms reachable from `start` (type and value, every constant, no
boundary) name `target`; the path if so. Bounded by the environment's size. -/
def reachPath (env : Environment) (start target : Name) : Option (List Name) := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array (Name × List Name) := #[(start, [start])]
  let mut i := 0
  for _ in [0:env.constants.map₁.size + 1000000] do
    if h : i < todo.size then
      let (n, path) := todo[i]
      i := i + 1
      if seen.contains n then continue
      seen := seen.insert n
      if n == target then return some path.reverse
      if let some ci := env.find? n then
        for c in ci.getUsedConstantsAsSet do
          unless seen.contains c do todo := todo.push (c, c :: path)
    else break
  return none

/-- `#reaches a b`: whether `a` depends on `b`, through any constant. -/
elab "#reaches " a:ident b:ident : command => do
  let env ← getEnv
  let a' ← liftCoreM <| realizeGlobalConstNoOverload a
  let b' ← liftCoreM <| realizeGlobalConstNoOverload b
  match reachPath env a' b' with
  | some p => logInfo m!"{a'} depends on {b'}: {p}"
  | none => logInfo m!"{a'} does not depend on {b'}"

/-- info: Cleap.Bridge.Certified.of_good_typed does not depend on KicsLean.Completes -/
#guard_msgs in #reaches Cleap.Bridge.Certified.of_good_typed KicsLean.Completes
/-- info: Cleap.Bridge.Certified.of_good_typed does not depend on KicsLean.Agrees -/
#guard_msgs in #reaches Cleap.Bridge.Certified.of_good_typed KicsLean.Agrees
/-- info: Cleap.Bridge.SourceSound.of_semA does not depend on KicsLean.Completes -/
#guard_msgs in #reaches Cleap.Bridge.SourceSound.of_semA KicsLean.Completes
/-- info: Cleap.Bridge.coversObs_of_derivation does not depend on KicsLean.Completes -/
#guard_msgs in #reaches Cleap.Bridge.coversObs_of_derivation KicsLean.Completes
/-- info: Cleap.Bridge.Correct.toReader does not depend on KicsLean.Completes -/
#guard_msgs in #reaches Cleap.Bridge.Correct.toReader KicsLean.Completes
/-- info: KicsLean.searchIStages_cert does not depend on KicsLean.Completes -/
#guard_msgs in #reaches KicsLean.searchIStages_cert KicsLean.Completes
/-- info: KicsLean.LawfulAlts does not depend on KicsLean.Simulates -/
#guard_msgs in #reaches KicsLean.LawfulAlts KicsLean.Simulates
/-- info: Cleap.Bridge.P6Client.correct does not depend on KicsLean.Completes -/
#guard_msgs in #reaches Cleap.Bridge.P6Client.correct KicsLean.Completes

/-! ## G6: step P4's counterexample, kept -/

open Cleap.Tests.ProdP5 in
/-- **G6.** For the good, typed pair of a number root and a pair root, the untyped existence
(`Completes.has_instance`'s obligation) fails, and the typed lemma holds and excludes the alias
map. -/
theorem g6 : ¬ UntypedObligation NNP ∧
    (∀ {Γ : TypingCtx} {D : DecisionMap} {t a : NNP}, D.WellScoped → Compatible Γ D →
      TermTyping.Typed Γ t → Normalize.probe D t = .value a → ∃ v, Instance (smodel Γ D) a v) ∧
    ¬ Compatible Cleap.Tests.ProdP4.Γ4 Cleap.Tests.ProdP4.xpAlias :=
  ⟨g4_untyped_fails, fun hD hC ht h => wellTyped_instance hD hC ht h, g4_typed_holds.2.2.1⟩

/-! ## I6: public statements that still assume `Completes` -/

/-- The modules whose public declarations (not under a `Tests` namespace) take `Completes` in
their statement, with the count of such declarations. -/
def completesUsers : MetaM (List (Name × Nat)) := do
  let env ← getEnv
  let mut m : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.map₁.toList do
    if n.isInternal then continue
    let some mod := env.getModuleIdxFor? n |>.bind (env.header.moduleNames[·.toNat]?) | continue
    unless (`KicsLean).isPrefixOf mod || (`Cleap).isPrefixOf mod do continue
    if (`Cleap.Tests).isPrefixOf mod || (`Cleap.Meta).isPrefixOf mod then continue
    if (`KicsLean.Tests).isPrefixOf mod then continue
    unless ci matches .thmInfo _ do continue
    if ci.type.getUsedConstantsAsSet.contains ``KicsLean.Completes then
      m := m.insert mod (m.getD mod 0 + 1)
  return m.toList.mergeSort (fun a b => a.1.toString ≤ b.1.toString)

/--
info: [(`KicsLean.Accumulated, 3), (`KicsLean.Capability, 2), (`KicsLean.Capsule, 4), (`KicsLean.Completeness, 9),
  (`KicsLean.Constrained, 4), (`KicsLean.ExactStore, 3), (`KicsLean.FairDiscovery, 6), (`KicsLean.FairSound, 7),
  (`KicsLean.MonoSem, 1), (`KicsLean.OpenAnswer, 3), (`KicsLean.SearchSound, 4)]
-/
#guard_msgs in #eval completesUsers

end Cleap.Bridge.P6Client
