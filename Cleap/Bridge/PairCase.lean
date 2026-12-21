import Cleap.Bridge.PairSound
import Cleap.Std.Ground
import Cleap.Std.Peano
library_module bridge

/-!
# Cleap.Bridge.PairCase: matchers reach the reference case function (step E3.2)

doc/TASK-E3.md H1, H4: the generic transport of step N4, which the generator's pairings use for a
`match` on a number, moved out of the example module `Cleap.Bridge.AtomPairedGen` (where it was
proved beside its examples). The declarations keep their names (H3): their namespace
`Cleap.Bridge.AtomPairedGen` doesn't match this module's path (REPORT-E3 lists them).

* `toRef_choice2`, `IsCaseG`, `IsCaseL`, `IsCaseG.toRef`, `IsCaseL.toRef`: a generated matcher
  (`q.M1.G`, `q.M1.L`) reaches `PVal.caseL` through `toRef`, given its defining equations.
* `s₀`, `hl`: the root of the supply and its holes, which generated pairings name.
-/

namespace Cleap.Bridge.AtomPairedGen

open Cleap.Source (Obs Val Tm Total Derives Env)
open KicsLean (Valuation Coherent ID)
open Cleap.Std (N)
open Cleap.Std (val)
open KicsLean (num)
open PVal PairSound

/-! ## Generic transport lemmas -/

theorem toRef_choice2 (i : ID) (a b : Unit → N.L) :
    (Cleap.choice2 i a b).toRef = Cleap.choice2 i (fun u => (a u).toRef) (fun u => (b u).toRef) := by
  unfold Cleap.choice2
  rw [Cleap.Tests.Milestone.toRef_hom.choice]
  congr 1; funext q
  rcases q with _ | _ | q
  · rfl
  · rfl
  · exact Cleap.Tests.Milestone.toRef_hom.fail

/-- The defining equations of a generated one-level matcher on a number (`q.M1.G`). -/
structure IsCaseG (G : (N.L → N.L) → Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L) : Prop where
  zero : ∀ k n c c₁, G k n c c₁ .zero = c ()
  succ : ∀ k n c c₁ x, G k n c c₁ (.succ x) = c₁ x
  choice : ∀ k n c c₁ i ars alts,
    G k n c c₁ (.choice i ars alts) = KicsLean.NonDet.choice i ars fun j => G k n c c₁ (alts j)
  fail : ∀ k n c c₁, G k n c c₁ .fail = KicsLean.NonDet.fail
  hole : ∀ k n c c₁ i, G k n c c₁ (.hole i) = N.L.narrow i k
  guard : ∀ k n c c₁ g cn x, G k n c c₁ (.guard g cn x) = KicsLean.NonDet.guard g cn (G k n c c₁ x)
  cut : ∀ k n c c₁, G k n c c₁ .cut = KicsLean.NonDet.cut

/-- The fuel levels of a generated matcher (`q.M1.L`). -/
structure IsCaseL (L : Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L)
    (G : (N.L → N.L) → Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L) : Prop where
  zero : ∀ c c₁ x, L 0 c c₁ x = G (fun _ => KicsLean.NonDet.cut) 0 c c₁ x
  succ : ∀ n c c₁ x, L (n + 1) c c₁ x = G (fun t => L n c c₁ t) (n + 1) c c₁ x

theorem IsCaseG.toRef {G : (N.L → N.L) → Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L}
    (hG : IsCaseG G) (k : N.L → N.L) (k' : KicsLean.N.L → KicsLean.N.L)
    (hk : ∀ t, (k t).toRef = k' t.toRef) (n : Nat) (c : Unit → N.L) (c₁ : N.L → N.L) :
    ∀ x : N.L, (G k n c c₁ x).toRef =
      caseG k' (c ()).toRef (fun p => (c₁ (N.L.ofRef p)).toRef) x.toRef
  | .zero => by rw [hG.zero]; rfl
  | .succ x => by
    rw [hG.succ]
    show (c₁ x).toRef = (c₁ (N.L.ofRef x.toRef)).toRef
    rw [N.L.ofRef_toRef]
  | .choice i ars alts => by
    rw [hG.choice, Cleap.Tests.Milestone.toRef_hom.choice]
    show KicsLean.NonDet.choice i ars _ = KicsLean.NonDet.choice i ars _
    congr 1; funext j; exact IsCaseG.toRef hG k k' hk n c c₁ (alts j)
  | .fail => by rw [hG.fail]; exact Cleap.Tests.Milestone.toRef_hom.fail
  | .hole i => by
    rw [hG.hole]
    show (N.L.narrow i k).toRef = KicsLean.N.L.narrow i k'
    unfold N.L.narrow KicsLean.N.L.narrow
    rw [Cleap.Tests.Milestone.toRef_hom.choice]
    congr 1; funext q
    rcases q with _ | _ | q
    · exact hk _
    · exact hk _
    · exact Cleap.Tests.Milestone.toRef_hom.fail
  | .guard g cn x => by
    rw [hG.guard, Cleap.Tests.Milestone.toRef_hom.guard, IsCaseG.toRef hG k k' hk n c c₁ x]; rfl
  | .cut => by rw [hG.cut]; exact Cleap.Tests.Milestone.toRef_hom.cut

/-- **A generated matcher is the reference case function** through `toRef`. -/
theorem IsCaseL.toRef {L : Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L}
    {G : (N.L → N.L) → Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L}
    (hL : IsCaseL L G) (hG : IsCaseG G) (c : Unit → N.L) (c₁ : N.L → N.L) :
    ∀ (n : Nat) (x : N.L),
      (L n c c₁ x).toRef = caseL n (c ()).toRef (fun p => (c₁ (N.L.ofRef p)).toRef) x.toRef
  | 0, x => by
    rw [hL.zero]
    exact hG.toRef _ _ (fun _ => Cleap.Tests.Milestone.toRef_hom.cut) 0 c c₁ x
  | n + 1, x => by
    rw [hL.succ]
    exact hG.toRef _ _ (fun t => IsCaseL.toRef hL hG c c₁ n t) (n + 1) c c₁ x

/-! ## The root of the supply and its holes -/

/-- The root of the supply. -/
abbrev s₀ : KicsLean.Supply := KicsLean.Supply.root

/-- A root hole. -/
abbrev hl (k : Nat) : KicsLean.N.L := .hole (Cleap.Supply.idAt k s₀)

end Cleap.Bridge.AtomPairedGen
