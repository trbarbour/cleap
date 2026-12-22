import Cleap.Bridge.PairGenRules
library_module bridge

/-!
# Cleap.Bridge.A7Case: the matchers of a predecessor (step A7, Z1, Z3, Z7)

doc/TASK-A7.md. A generated matcher on a number is read through `toRef` as a reference case
function. `IsCaseL` (`PairCase`) reads the matcher of two alternatives whose second is given the
predecessor. This module reads two more:

* **An ignored predecessor** (`IsSkip`): the successor continuation takes `Unit`. Its reference form
  is `caseL` at a constant successor branch (`IsSkip.toRef`).
* **Three alternatives** (`IsThree`, `IsThreeSkip`): `0`, `succ 0` and `succ (succ w)`; the third
  continuation takes `w`, or `Unit`. The generated matcher is a pair of functions, one for the number
  and one for its predecessor, and a hole of either is narrowed at one fuel level less. Its reference
  form is `caseV`, the case whose successor branch is itself read at the fuel left, over `caseL`.

**The evidence** (Z3) is the matcher's defining equations at each constructor (`CaseAt`), each
checked by `rfl` when the matcher is read: which continuation each constructor selects and the field
it is given, that a hole is narrowed and continues, and that every other constructor (`choice`,
`fail`, `guard`, `cut`) passes through without selecting. A constructor below the predecessor's own
is in no equation, so nothing beyond the predecessor is inspected.

**More alternatives** (Z7). `caseV` takes any successor branch over a fuel, so the matcher of four is
`caseV` over `caseV` over `caseL`, and `CaseAt.toRef` reads each of its functions as it does here.
Only three are served.
-/

namespace Cleap.Bridge.A7Case

open KicsLean (Valuation Coherent ID)
open Cleap.Std (N)
open Cleap.Source (Val)
open KicsLean.N.L (Approx)
open PVal PairComplete

/-! ## The reference case over a fuel-indexed successor branch -/

/-- **The case whose successor branch is read at the fuel left**: a hole is narrowed once per level,
and the successor branch `F` is taken at the level where the constructor is met. `caseL` is the
instance at a constant `F`. -/
def caseV : Nat → KicsLean.N.L → (Nat → KicsLean.N.L → KicsLean.N.L) → KicsLean.N.L → KicsLean.N.L
  | 0, z, F => caseG (fun _ => .cut) z (F 0)
  | n + 1, z, F => caseG (caseV n z F) z (F (n + 1))

/-- `caseL` is `caseV` at a successor branch that does not depend on the fuel. -/
theorem caseV_const (z : KicsLean.N.L) (f : KicsLean.N.L → KicsLean.N.L) :
    ∀ n, caseV n z (fun _ => f) = caseL n z f
  | 0 => rfl
  | n + 1 => by unfold caseV caseL; rw [caseV_const z f n]

/-- One fuel level is enough for a case: only the scrutinee's own holes are narrowed. -/
theorem caseL_level (z : KicsLean.N.L) (f : KicsLean.N.L → KicsLean.N.L) (n m : Nat) :
    ∀ t : KicsLean.N.L, caseL (n + 1) z f t = caseL (m + 1) z f t
  | .zero => rfl
  | .succ _ => rfl
  | .choice i ars alts => by
    rw [caseL_choice, caseL_choice]; congr 1; funext j; exact caseL_level z f n m (alts j)
  | .fail => rfl
  | .hole i => by
    rw [caseL_hole, caseL_hole]; congr 1; funext q
    rcases q with _ | _ | q
    · exact (caseL_zero ..).trans (caseL_zero ..).symm
    · exact (caseL_succ ..).trans (caseL_succ ..).symm
    · rfl
  | .guard g c x => by rw [caseL_guard, caseL_guard, caseL_level z f n m x]
  | .cut => rfl

/-- **Two levels are enough for three alternatives**, and the matcher is then the nested case: one
level for the number's hole, one for its predecessor's. -/
theorem caseV_nested (z a : KicsLean.N.L) (b : KicsLean.N.L → KicsLean.N.L) (n : Nat) :
    ∀ t : KicsLean.N.L,
      caseV (n + 2) z (fun m => caseL m a b) t = caseL (n + 1) z (caseL (n + 1) a b) t
  | .zero => rfl
  | .succ x => caseL_level a b (n + 1) n x
  | .choice i ars alts => by
    rw [caseL_choice]
    show KicsLean.N.L.choice i ars _ = KicsLean.N.L.choice i ars _
    congr 1; funext j; exact caseV_nested z a b n (alts j)
  | .fail => rfl
  | .hole i => by
    rw [caseL_hole]
    show KicsLean.NonDet.choice i [0, 1] _ = _
    congr 1; funext q
    rcases q with _ | _ | q
    · exact (caseL_zero ..).symm
    · show caseL (n + 1) a b _ = _
      exact (caseL_succ n z (caseL (n + 1) a b) _).symm
    · rfl
  | .guard g c x => by
    rw [caseL_guard]
    show KicsLean.N.L.guard g c _ = KicsLean.N.L.guard g c _
    congr 1; exact caseV_nested z a b n x
  | .cut => rfl

/-! ## The evidence of a generated matcher -/

/-- **The defining equations of one function of a generated matcher** (`q.M1.G`, `q.M1.A2.G`) at its
continuations: `z` at zero, `f` at the predecessor of a successor, `k` after narrowing a hole. -/
structure CaseAt (g k : N.L → N.L) (z : N.L) (f : N.L → N.L) : Prop where
  zero : g .zero = z
  succ : ∀ x, g (.succ x) = f x
  choice : ∀ i ars alts, g (.choice i ars alts) = KicsLean.NonDet.choice i ars fun j => g (alts j)
  fail : g .fail = KicsLean.NonDet.fail
  hole : ∀ i, g (.hole i) = N.L.narrow i k
  guard : ∀ h cn x, g (.guard h cn x) = KicsLean.NonDet.guard h cn (g x)
  cut : g .cut = KicsLean.NonDet.cut

/-- One function of a matcher is one level of the reference case, through `toRef`. -/
theorem CaseAt.toRef {g k : N.L → N.L} {z : N.L} {f : N.L → N.L} (h : CaseAt g k z f)
    {k' : KicsLean.N.L → KicsLean.N.L} (hk : ∀ t, (k t).toRef = k' t.toRef)
    {f' : KicsLean.N.L → KicsLean.N.L} (hf : ∀ t, (f t).toRef = f' t.toRef) :
    ∀ x : N.L, (g x).toRef = caseG k' z.toRef f' x.toRef
  | .zero => by rw [h.zero]; rfl
  | .succ x => by rw [h.succ]; exact hf x
  | .choice i ars alts => by
    rw [h.choice, Cleap.Tests.Milestone.toRef_hom.choice]
    show KicsLean.NonDet.choice i ars _ = KicsLean.NonDet.choice i ars _
    congr 1; funext j; exact h.toRef hk hf (alts j)
  | .fail => by rw [h.fail]; exact Cleap.Tests.Milestone.toRef_hom.fail
  | .hole i => by
    rw [h.hole]
    show (N.L.narrow i k).toRef = KicsLean.N.L.narrow i k'
    unfold N.L.narrow KicsLean.N.L.narrow
    rw [Cleap.Tests.Milestone.toRef_hom.choice]
    congr 1; funext q
    rcases q with _ | _ | q
    · exact hk _
    · exact hk _
    · exact Cleap.Tests.Milestone.toRef_hom.fail
  | .guard g cn x => by
    rw [h.guard, Cleap.Tests.Milestone.toRef_hom.guard, h.toRef hk hf x]; rfl
  | .cut => by rw [h.cut]; exact Cleap.Tests.Milestone.toRef_hom.cut

theorem cutRef (t : N.L) :
    ((fun _ => KicsLean.NonDet.cut : N.L → N.L) t).toRef = (fun _ => .cut : KicsLean.N.L → KicsLean.N.L) t.toRef :=
  Cleap.Tests.Milestone.toRef_hom.cut

/-! ### The successor branch ignores its predecessor (Z1) -/

/-- **A matcher whose successor continuation takes `Unit`**: its level and its fuel recursion. -/
structure IsSkip (L : Nat → (Unit → N.L) → (Unit → N.L) → N.L → N.L)
    (G : (N.L → N.L) → Nat → (Unit → N.L) → (Unit → N.L) → N.L → N.L) : Prop where
  at_ : ∀ k n c c₁, CaseAt (G k n c c₁) k (c ()) (fun _ => c₁ ())
  zero : ∀ c c₁ x, L 0 c c₁ x = G (fun _ => KicsLean.NonDet.cut) 0 c c₁ x
  succ : ∀ n c c₁ x, L (n + 1) c c₁ x = G (fun t => L n c c₁ t) (n + 1) c c₁ x

/-- **Its reference form**: the case at a constant successor branch. -/
theorem IsSkip.toRef {L : Nat → (Unit → N.L) → (Unit → N.L) → N.L → N.L}
    {G : (N.L → N.L) → Nat → (Unit → N.L) → (Unit → N.L) → N.L → N.L} (h : IsSkip L G)
    (c c₁ : Unit → N.L) :
    ∀ (n : Nat) (x : N.L), (L n c c₁ x).toRef = caseL n (c ()).toRef (fun _ => (c₁ ()).toRef) x.toRef
  | 0, x => by rw [h.zero]; exact (h.at_ _ _ _ _).toRef cutRef (fun _ => rfl) x
  | n + 1, x => by rw [h.succ]; exact (h.at_ _ _ _ _).toRef (h.toRef c c₁ n) (fun _ => rfl) x

/-! ### Three alternatives (Z3) -/

/-- **A matcher of three alternatives**, at the continuations `z`, `a` and `b`: the functions of the
number (`L`, `G`) and of its predecessor (`L₂`, `G₂`), each with its level and its fuel recursion. A
hole of the number continues in `L`, a hole of the predecessor in `L₂`. -/
structure IsThreeAt (L L₂ : Nat → N.L → N.L) (G G₂ : (N.L → N.L) → (N.L → N.L) → Nat → N.L → N.L)
    (z a : N.L) (b : N.L → N.L) : Prop where
  outer : ∀ k k₂ n, CaseAt (G k k₂ n) k z (G₂ k k₂ n)
  inner : ∀ k k₂ n, CaseAt (G₂ k k₂ n) k₂ a b
  zero : ∀ x, L 0 x = G (fun _ => KicsLean.NonDet.cut) (fun _ => KicsLean.NonDet.cut) 0 x
  succ : ∀ n x, L (n + 1) x = G (fun t => L n t) (fun t => L₂ n t) (n + 1) x
  zero₂ : ∀ x, L₂ 0 x = G₂ (fun _ => KicsLean.NonDet.cut) (fun _ => KicsLean.NonDet.cut) 0 x
  succ₂ : ∀ n x, L₂ (n + 1) x = G₂ (fun t => L n t) (fun t => L₂ n t) (n + 1) x

section ThreeAt

variable {L L₂ : Nat → N.L → N.L} {G G₂ : (N.L → N.L) → (N.L → N.L) → Nat → N.L → N.L}
  {z a : N.L} {b : N.L → N.L}

theorem IsThreeAt.toRef₂ (h : IsThreeAt L L₂ G G₂ z a b) :
    ∀ (n : Nat) (x : N.L), (L₂ n x).toRef = caseL n a.toRef (fun p => (b (N.L.ofRef p)).toRef) x.toRef
  | 0, x => by
    rw [h.zero₂]; exact (h.inner _ _ _).toRef cutRef (fun t => by rw [N.L.ofRef_toRef]) x
  | n + 1, x => by
    rw [h.succ₂]; exact (h.inner _ _ _).toRef (h.toRef₂ n) (fun t => by rw [N.L.ofRef_toRef]) x

/-- **Its reference form**: `caseV` over the predecessor's case. -/
theorem IsThreeAt.toRef (h : IsThreeAt L L₂ G G₂ z a b) :
    ∀ (n : Nat) (x : N.L), (L n x).toRef =
      caseV n z.toRef (fun m => caseL m a.toRef fun p => (b (N.L.ofRef p)).toRef) x.toRef
  | 0, x => by
    rw [h.zero]
    exact (h.outer _ _ _).toRef cutRef (fun t => by rw [← h.zero₂]; exact h.toRef₂ 0 t) x
  | n + 1, x => by
    rw [h.succ]
    exact (h.outer _ _ _).toRef (h.toRef n) (fun t => by rw [← h.succ₂]; exact h.toRef₂ (n + 1) t) x

end ThreeAt

/-- The type of a matcher of three alternatives, its last continuation of type `B`. -/
abbrev Three (B : Type) := (Unit → N.L) → (Unit → N.L) → B → N.L → N.L

/-- **The matcher of `0`, `succ 0` and `succ (succ w)`**: the third continuation is given `w`. -/
def IsThree (L L₂ : Nat → Three (N.L → N.L))
    (G G₂ : (N.L → N.L) → (N.L → N.L) → Nat → Three (N.L → N.L)) : Prop :=
  ∀ c c₁ c₂, IsThreeAt (fun n => L n c c₁ c₂) (fun n => L₂ n c c₁ c₂) (fun k k₂ n => G k k₂ n c c₁ c₂)
    (fun k k₂ n => G₂ k k₂ n c c₁ c₂) (c ()) (c₁ ()) c₂

/-- **The same with the third continuation ignoring `w`.** -/
def IsThreeSkip (L L₂ : Nat → Three (Unit → N.L))
    (G G₂ : (N.L → N.L) → (N.L → N.L) → Nat → Three (Unit → N.L)) : Prop :=
  ∀ c c₁ c₂, IsThreeAt (fun n => L n c c₁ c₂) (fun n => L₂ n c c₁ c₂) (fun k k₂ n => G k k₂ n c c₁ c₂)
    (fun k k₂ n => G₂ k k₂ n c c₁ c₂) (c ()) (c₁ ()) (fun _ => c₂ ())

theorem IsThree.toRef {L L₂ : Nat → Three (N.L → N.L)}
    {G G₂ : (N.L → N.L) → (N.L → N.L) → Nat → Three (N.L → N.L)} (h : IsThree L L₂ G G₂)
    (c c₁ : Unit → N.L) (c₂ : N.L → N.L) (n : Nat) (x : N.L) :
    (L n c c₁ c₂ x).toRef = caseV n (c ()).toRef
      (fun m => caseL m (c₁ ()).toRef fun p => (c₂ (N.L.ofRef p)).toRef) x.toRef :=
  (h c c₁ c₂).toRef n x

theorem IsThreeSkip.toRef {L L₂ : Nat → Three (Unit → N.L)}
    {G G₂ : (N.L → N.L) → (N.L → N.L) → Nat → Three (Unit → N.L)} (h : IsThreeSkip L L₂ G G₂)
    (c c₁ c₂ : Unit → N.L) (n : Nat) (x : N.L) :
    (L n c c₁ c₂ x).toRef = caseV n (c ()).toRef
      (fun m => caseL m (c₁ ()).toRef fun _ => (c₂ ()).toRef) x.toRef :=
  (h c c₁ c₂).toRef n x

/-! ## What a compiled match of three selects (H2) -/

/-- The alternative of a match on `0`, `succ 0`, `succ (succ w)`. -/
inductive Alt where
  | zero
  | one
  | more (w : Val .nat)

/-- **The alternative a number selects, defined or not**: none while the constructor the match inspects is
undefined; `w` itself is never inspected. -/
def select : Val .nat → Option Alt
  | .bot => none
  | .nzero => some .zero
  | .succ .bot => none
  | .succ .nzero => some .one
  | .succ (.succ w) => some (.more w)

/-- One and only one alternative is selected at each total number. -/
theorem select_total {v : Val .nat} (h : Cleap.Source.Total v) : (select v).isSome := by
  cases h with
  | nzero => rfl
  | succ h => cases h <;> rfl

end Cleap.Bridge.A7Case
