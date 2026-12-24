import Cleap.Bridge.G15Open
library_module bridge

/-!
# Cleap.Bridge.G17Proj: a projection is the match that returns the field (step G17.1)

doc/TASK-G17.md E1 to E3. The lift reads `q.1` as the owner's open projection `Prod.L.fstO q`. Its meaning is that of
`match q with | (a, _) => a` at the same place. `IsField` states what a lifted `match` does that returns a field: one
equation for each form of the pair. `fst_is_match` and `snd_is_match` prove that the open projection means the same
under every valuation, for every pair: a choice above the pair or in it, a guard, a failure, and a pair that isn't
known yet. The two differ in one point, which no valuation sees: narrowing an unknown pair lists a failing alternative
that the pair doesn't have.

The equations of `IsField` hold for the generated code by `rfl` (`Cleap/Bridge/G17Tests.lean`).
-/

namespace Cleap.Bridge.G17Proj

open KicsLean

/-- **The joint meaning reads a choice by its selected alternative, and a guard by its body.** Evidence passed by name,
as `G15Open.SoleChoice` is. -/
structure ReadsParts (α : Type) (β : outParam Type) [NonDet α] [JointSem α β] : Prop where
  choice : ∀ {σ : Valuation} {i : ID} {ars : List Nat} {x y : Nat → α},
    (∀ k, k < ars.length → JointSem.semA σ (x k) = JointSem.semA σ (y k)) →
    JointSem.semA σ (NonDet.choice i ars x) = JointSem.semA σ (NonDet.choice i ars y)
  guard : ∀ {σ : Valuation} {g : ID} {c : Constraint} {x y : α}, JointSem.semA σ x = JointSem.semA σ y →
    JointSem.semA σ (NonDet.guard g c x) = JointSem.semA σ (NonDet.guard g c y)

/-- **A match that returns a field**, as the lift generates it at one level of fuel: `out` is the field of a known pair,
`k` what is done with an unknown pair once it is opened. -/
structure IsField {α β γ : Type} [NonDet α] [NonDet β] [NonDet γ] (out : α → β → γ) (M : Prod.L α β → γ) : Prop where
  pair : ∀ x y, M (.mk x y) = out x y
  choice : ∀ i ars alts, M (.choice i ars alts) = NonDet.choice i ars fun k => M (alts k)
  guard : ∀ g c x, M (.guard g c x) = NonDet.guard g c (M x)
  fail : M .fail = NonDet.fail
  cut : M .cut = NonDet.cut
  hole : ∀ i, ∃ k : Prod.L α β → γ, M (.hole i) = Prod.L.narrow i k ∧
    k (.mk (NonDet.hole (.arg 0 i)) (NonDet.hole (.arg 1 i))) =
      out (NonDet.hole (.arg 0 i)) (NonDet.hole (.arg 1 i))

variable {α β α' : Type} [NonDet α] [NonDet β]

/-- **`q.1` means `match q with | (a, _) => a`** (E1). -/
theorem fst_is_match [JointSem α α'] (r : ReadsParts α α') {M : Prod.L α β → α} (h : IsField (fun x _ => x) M)
    (σ : Valuation) : ∀ p, JointSem.semA σ (Prod.L.fstO p) = JointSem.semA σ (M p)
  | .mk _ _ => by rw [h.pair]; rfl
  | .choice _ _ alts => by rw [h.choice]; exact r.choice fun k _ => fst_is_match r h σ (alts k)
  | .guard _ _ x => by rw [h.guard]; exact r.guard (fst_is_match r h σ x)
  | .fail => by rw [h.fail]; rfl
  | .cut => by rw [h.cut]; rfl
  | .hole i => by
    obtain ⟨k, hk, he⟩ := h.hole i
    rw [hk]
    refine r.choice fun j hj => ?_
    match j, hj with
    | 0, _ => exact congrArg _ he.symm

/-- **`q.2` means `match q with | (_, b) => b`** (E1). -/
theorem snd_is_match {β' : Type} [JointSem β β'] (r : ReadsParts β β') {M : Prod.L α β → β}
    (h : IsField (fun _ y => y) M) (σ : Valuation) : ∀ p, JointSem.semA σ (Prod.L.sndO p) = JointSem.semA σ (M p)
  | .mk _ _ => by rw [h.pair]; rfl
  | .choice _ _ alts => by rw [h.choice]; exact r.choice fun k _ => snd_is_match r h σ (alts k)
  | .guard _ _ x => by rw [h.guard]; exact r.guard (snd_is_match r h σ x)
  | .fail => by rw [h.fail]; rfl
  | .cut => by rw [h.cut]; rfl
  | .hole i => by
    obtain ⟨k, hk, he⟩ := h.hole i
    rw [hk]
    refine r.choice fun j hj => ?_
    match j, hj with
    | 0, _ => exact congrArg _ he.symm

theorem choose_lt {σ : Valuation} {i : ID} {ars : List Nat} {k : Nat} (h : choose σ i ars = some k) :
    k < ars.length := by
  unfold choose at h
  split at h
  · rename_i hn
    cases h
    rw [nth_eq] at hn
    exact (List.getElem?_eq_some_iff.mp hn).1
  · cases h

/-- The numbers'. -/
theorem readsN : ReadsParts Cleap.Std.N.L Cleap.Std.N where
  choice {σ i ars x y} h := by
    show Sem.map _ (KicsLean.N.L.semA σ (.choice i ars fun k => Cleap.Std.N.L.toRef (x k))) =
      Sem.map _ (KicsLean.N.L.semA σ (.choice i ars fun k => Cleap.Std.N.L.toRef (y k)))
    simp only [KicsLean.N.L.semA]
    cases hc : choose σ i ars with
    | none => rfl
    | some k => exact h k (choose_lt hc)
  guard {σ g c x y} h := by
    have h' : Sem.map _ (KicsLean.N.L.semA σ (Cleap.Std.N.L.toRef x)) =
      Sem.map _ (KicsLean.N.L.semA σ (Cleap.Std.N.L.toRef y)) := h
    show Sem.map _ (KicsLean.N.L.semA σ (.guard g c (Cleap.Std.N.L.toRef x))) =
      Sem.map _ (KicsLean.N.L.semA σ (.guard g c (Cleap.Std.N.L.toRef y)))
    cases c with
    | atom a => simp only [KicsLean.N.L.semA]; split <;> first | exact h' | rfl
    | bind bs => simp only [KicsLean.N.L.semA]; split <;> first | exact h' | rfl

end Cleap.Bridge.G17Proj
