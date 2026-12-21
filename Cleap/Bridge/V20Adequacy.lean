import Cleap.Bridge.Regions
import Cleap.Bridge.RecLSLift

/-!
# Cleap.Bridge.V20Adequacy: the invocation and selection relations are adequate (step V20.1)

doc/TASK-V20.md W4, W6, H1, H2, T3. Step V19.4 proved uniqueness for two relations: `Invoked`
(the invocations of the one-recursive-call recursion `recLS`) and the match tree of the case-tree
matcher. Uniqueness alone is vacuous for a relation that leaves invocations out: the empty relation
satisfies it. This module proves the other half, **adequacy**, against the defining equations.

* **H1** (`recLS_adequate`): `recLS` depends on its step only at the invocations `Invoked` lists,
  with their depth, fuel, supply and predecessor: two steps that agree there give the same result,
  for every fuel, supply and input. So every application of the step that the equations make is in
  the relation. Through `IsRecLS.toRef` the same holds for every generated recursion of this shape
  (`IsRecLS.adequate`): the generated equations, not a hand model, decide.
* **H2** (`caseL_adequate`, `caseL_selected`): for the case-tree matcher, `Selects n x π o` says
  that the scrutinee `x`, on the decision path `π`, selects the continuation `o` (`none` the
  nullary one, `some y` the unary one at `y`). It is defined from the scrutinee alone. The matcher
  depends on its continuations only at the selected calls (adequacy), and on the path `π` it
  reaches exactly the selected call (`caseL_selected`): the alternative used is the selected one,
  not some alternative. On one path at most one call is selected (`Selects.unique`).
* **T3**: the empty relation satisfies V19's `J7` and is not adequate (`empty_J7`,
  `empty_not_adequate`); likewise the empty selection (`emptySel_not_adequate`).

Uniqueness is used per path and per depth (V19's `Invoked.unique`, `Selects.unique`): the level
the consumer of step V20.2 needs (W5).
-/

namespace Cleap.Bridge.V20Adequacy

open KicsLean (ID)
open Cleap.Bridge.AllocRec (recLS StepS deep)
open Cleap.Bridge.Regions (Invoked J7 recInv MatchTree matchTree lowerL caseL_eq_lower caseL_zero
  caseL_succ matchTree_fill callOut)
open Cleap.Std (N)
open Cleap.Bridge.AtomPairedGen (IsCaseG IsCaseL)

/-! ## H1: adequacy of `Invoked` -/

/-- **Adequacy, stated for any relation** (W4). `I π k m s' p`: on the path `π`, the recursion
called at fuel `n`, supply `s` on `x` invokes its step at depth `k`, fuel `m`, supply `s'` and
predecessor `p`. The relation is adequate when the recursion's result depends on its step only at
the listed invocations. -/
def Adequate (n : Nat) (s : List Nat) (x : KicsLean.N.L)
    (I : List Nat → Nat → Nat → List Nat → KicsLean.N.L → Prop) : Prop :=
  ∀ (tz : Nat → KicsLean.N.L) (st st' : StepS),
    (∀ π k m s' p, I π k m s' p → ∀ r, st m s' p r = st' m s' p r) →
    recLS tz st n s x = recLS tz st' n s x

/-- **H1: `Invoked` is adequate.** Two steps that agree at every invocation `Invoked` lists give
the same recursion, at every fuel, supply and input. -/
theorem recLS_adequate (tz : Nat → KicsLean.N.L) (st st' : StepS) :
    ∀ (n : Nat) (s : List Nat) (x : KicsLean.N.L),
      (∀ π k m s' p, Invoked n s x π k m s' p → ∀ r, st m s' p r = st' m s' p r) →
      recLS tz st n s x = recLS tz st' n s x := by
  intro n
  induction n with
  | zero =>
    intro s x
    induction x generalizing s with
    | zero => intro _; rw [AllocRec.recLS_zero, AllocRec.recLS_zero]
    | succ p ih =>
      intro h
      rw [AllocRec.recLS_succ, AllocRec.recLS_succ,
        ih (0 :: s) fun π k m s' p' hi => h π (k + 1) m s' p' (.deeper hi)]
      exact h [] 0 0 s p .here _
    | choice i ars alts ih =>
      intro h
      rw [AllocRec.recLS_choice, AllocRec.recLS_choice]
      congr 1; funext j
      exact ih j s fun π k m s' p hi => h (j :: π) k m s' p (.alt hi)
    | fail => intro _; rfl
    | hole i => intro _; rfl
    | guard g c x ih =>
      intro h
      rw [AllocRec.recLS_guard, AllocRec.recLS_guard]
      exact congrArg _ (ih s fun π k m s' p hi => h π k m s' p (.guard hi))
    | cut => intro _; rfl
  | succ n ihn =>
    intro s x
    induction x generalizing s with
    | zero => intro _; rw [AllocRec.recLS_zero, AllocRec.recLS_zero]
    | succ p ih =>
      intro h
      rw [AllocRec.recLS_succ, AllocRec.recLS_succ,
        ih (0 :: s) fun π k m s' p' hi => h π (k + 1) m s' p' (.deeper hi)]
      exact h [] 0 (n + 1) s p .here _
    | choice i ars alts ih =>
      intro h
      rw [AllocRec.recLS_choice, AllocRec.recLS_choice]
      congr 1; funext j
      exact ih j s fun π k m s' p hi => h (j :: π) k m s' p (.alt hi)
    | fail => intro _; rfl
    | hole i =>
      intro h
      rw [AllocRec.recLS_hole, AllocRec.recLS_hole]
      show KicsLean.NonDet.choice i [0, 1] _ = KicsLean.NonDet.choice i [0, 1] _
      congr 1; funext j
      rcases j with _ | _ | j
      · show recLS tz st n s .zero = recLS tz st' n s .zero
        rw [AllocRec.recLS_zero, AllocRec.recLS_zero]
      · exact ihn s _ fun π k m s' p hi => h (1 :: π) k m s' p (.hole hi)
      · rfl
    | guard g c x ih =>
      intro h
      rw [AllocRec.recLS_guard, AllocRec.recLS_guard]
      exact congrArg _ (ih s fun π k m s' p hi => h π k m s' p (.guard hi))
    | cut => intro _; rfl

/-- H1 as `Adequate`. -/
theorem invoked_adequate (n : Nat) (s : List Nat) (x : KicsLean.N.L) :
    Adequate n s x (Invoked n s x) :=
  fun tz st st' h => recLS_adequate tz st st' n s x h

/-- **H1 for a generated recursion.** Two generated recursions with a supply (the equations
`IsRecLS`, `IsRecGS`, each field `rfl` for a generated function) with the same zero branch, whose
steps agree, through `toRef`, at every invocation `Invoked` lists for the scrutinee, give the same
result. -/
theorem IsRecLS.adequate {P : Type} {L L₂ : Nat → KicsLean.Supply → P → N.L → N.L}
    {G G₂ : (KicsLean.Supply → P → N.L → N.L) → Nat → KicsLean.Supply → P → N.L → N.L}
    {z : Nat → P → N.L} {st st₂ : Nat → KicsLean.Supply → P → N.L → N.L → N.L}
    (hL : PairRecGen.IsRecLS L G) (hG : PairRecGen.IsRecGS G z st)
    (hL₂ : PairRecGen.IsRecLS L₂ G₂) (hG₂ : PairRecGen.IsRecGS G₂ z st₂)
    {st' st₂' : Nat → KicsLean.Supply → P → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hst : ∀ n s b p q, (st n s b p q).toRef = st' n s b p.toRef q.toRef)
    (hst₂ : ∀ n s b p q, (st₂ n s b p q).toRef = st₂' n s b p.toRef q.toRef)
    (n : Nat) (s : KicsLean.Supply) (b : P) (x : N.L)
    (h : ∀ π k m s' p, Invoked n s x.toRef π k m s' p → ∀ r, st' m s' b p r = st₂' m s' b p r) :
    (L n s b x).toRef = (L₂ n s b x).toRef := by
  rw [PairRecGen.IsRecLS.toRef hL hG (fun _ _ => rfl) hst,
    PairRecGen.IsRecLS.toRef hL₂ hG₂ (fun _ _ => rfl) hst₂]
  exact recLS_adequate _ _ _ n s x.toRef h

/-! ## T3: the empty relation -/

/-- The empty invocation relation. -/
def emptyInv (_s _π : List Nat) (_k : Nat) (_s' : List Nat) : Prop := False

/-- Uniqueness (V19's `J7`) holds for the empty relation, vacuously. -/
theorem empty_J7 (A : List Nat) : J7 A emptyInv := fun h => h.elim

/-- **The empty relation is not adequate**: on `succ zero` the recursion applies its step, and two
steps that differ there (and agree on the empty relation's nothing) give different results. -/
theorem empty_not_adequate (s : List Nat) :
    ¬ Adequate 0 s (.succ .zero) fun _ _ _ _ _ => False := by
  intro h
  have := h (fun _ => .zero) (fun _ _ _ _ => .zero) (fun _ _ _ _ => .fail) (fun _ _ _ _ _ f => f.elim)
  rw [AllocRec.recLS_succ, AllocRec.recLS_succ] at this
  exact KicsLean.N.L.noConfusion this

/-- And `Invoked` itself is adequate there, with the invocation the empty relation misses. -/
example (s : List Nat) : Invoked 0 s (.succ .zero) [] 0 0 s .zero := .here

/-! ## H2: the matcher selects one continuation, and uses the selected one -/

/-- **The call the scrutinee selects** (W6), from the scrutinee alone: `Selects n x π o` when `x`,
on the decision path `π` at fuel `n`, selects the nullary continuation (`o = none`) or the unary
one at `y` (`o = some y`). A narrowed hole at fuel `n + 1` selects the nullary call on
alternative `0` and the unary call on the hole's child on alternative `1`; at fuel `0` nothing. -/
inductive Selects : Nat → N.L → List Nat → Option N.L → Prop
  | zero {n : Nat} : Selects n .zero [] none
  | succ {n : Nat} {y : N.L} : Selects n (.succ y) [] (some y)
  | alt {n : Nat} {i : ID} {ars : List Nat} {alts : Nat → N.L} {j : Nat} {π : List Nat}
      {o : Option N.L} : Selects n (alts j) π o → Selects n (.choice i ars alts) (j :: π) o
  | guard {n : Nat} {g : ID} {cn : KicsLean.Constraint} {x : N.L} {π : List Nat} {o : Option N.L} :
      Selects n x π o → Selects n (.guard g cn x) π o
  | holeZero {n : Nat} {i : ID} : Selects (n + 1) (.hole i) [0] none
  | holeSucc {n : Nat} {i : ID} : Selects (n + 1) (.hole i) [1] (some (.hole (.child 0 i)))

/-- **At most one selected call on a path**: two selections whose paths lie on one path are the
same selection. -/
theorem Selects.unique {n : Nat} {x : N.L} {π₁ π₂ : List Nat} {o₁ o₂ : Option N.L}
    (h₁ : Selects n x π₁ o₁) (h₂ : Selects n x π₂ o₂) (hπ : π₁ <+: π₂) : π₁ = π₂ ∧ o₁ = o₂ := by
  induction h₁ generalizing π₂ o₂ with
  | zero => cases h₂; exact ⟨rfl, rfl⟩
  | succ => cases h₂; exact ⟨rfl, rfl⟩
  | alt _ ih =>
    cases h₂ with
    | alt h₂ =>
      obtain ⟨t, ht⟩ := hπ
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, ht⟩ := ht
      obtain ⟨e, e'⟩ := ih h₂ ⟨t, ht⟩
      exact ⟨e ▸ rfl, e'⟩
  | guard _ ih => cases h₂ with
    | guard h₂ => exact ih h₂ hπ
  | holeZero =>
    cases h₂ with
    | holeZero => exact ⟨rfl, rfl⟩
    | holeSucc =>
      obtain ⟨t, ht⟩ := hπ
      simp at ht
  | holeSucc =>
    cases h₂ with
    | holeZero =>
      obtain ⟨t, ht⟩ := hπ
      simp at ht
    | holeSucc => exact ⟨rfl, rfl⟩

/-- **The output a path reaches**, through choices and guards (on `N.L`, as V19's `Reaches` on the
reference numbers). -/
inductive ReachesN : N.L → List Nat → N.L → Prop
  | refl (t : N.L) : ReachesN t [] t
  | alt {i : ID} {ars : List Nat} {alts : Nat → N.L} {j : Nat} {π : List Nat} {t : N.L} :
      ReachesN (alts j) π t → ReachesN (.choice i ars alts) (j :: π) t
  | guard {g : ID} {c : KicsLean.Constraint} {x : N.L} {π : List Nat} {t : N.L} :
      ReachesN x π t → ReachesN (.guard g c x) π t

variable {L : Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L}
  {G : (N.L → N.L) → Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L}

/-- **H2, the selected call is the one used.** On a path on which the scrutinee selects `o`, the
matcher's result is the call `o` of its continuations, whatever they are. -/
theorem caseL_selected (hL : IsCaseL L G) (hG : IsCaseG G) (c : Unit → N.L) (c₁ : N.L → N.L) :
    ∀ {n : Nat} {x : N.L} {π : List Nat} {o : Option N.L}, Selects n x π o →
      ReachesN (L n c c₁ x) π (callOut c c₁ o) := by
  intro n x π o h
  rw [caseL_eq_lower hL, matchTree_fill hL hG]
  induction h with
  | zero => cases ‹Nat› <;> exact .refl _
  | succ => cases ‹Nat› <;> exact .refl _
  | @alt n i ars alts j π o _ ih =>
    have e : matchTree n (.choice i ars alts) = .choice i ars fun j => matchTree n (alts j) := by
      cases n <;> rfl
    rw [e]; exact .alt ih
  | @guard n g cn x π o _ ih =>
    have e : matchTree n (.guard g cn x) = .guard g cn (matchTree n x) := by cases n <;> rfl
    rw [e]; exact .guard ih
  | holeZero => exact .alt (.refl _)
  | holeSucc => exact .alt (.refl _)

/-- **Adequacy for the matcher, stated for any selection relation** (W4, W6). -/
def SelAdequate (L : Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L) (n : Nat) (x : N.L)
    (S : List Nat → Option N.L → Prop) : Prop :=
  ∀ (c c' : Unit → N.L) (c₁ c₁' : N.L → N.L),
    (∀ π o, S π o → callOut c c₁ o = callOut c' c₁' o) → L n c c₁ x = L n c' c₁' x

/-- **H2, adequacy.** The matcher depends on its continuations only at the calls the scrutinee
selects: continuations that agree there give the same result, at every fuel and scrutinee. -/
theorem caseL_adequate (hL : IsCaseL L G) (hG : IsCaseG G) (n : Nat) (x : N.L) :
    SelAdequate L n x (Selects n x) := by
  intro c c' c₁ c₁' h
  rw [caseL_eq_lower hL, caseL_eq_lower hL, matchTree_fill hL hG, matchTree_fill hL hG]
  induction x with
  | zero => cases n <;> exact h [] none .zero
  | succ y => cases n <;> exact h [] (some y) .succ
  | choice i ars alts ih =>
    have e : ∀ n, matchTree n (.choice i ars alts) = .choice i ars fun j => matchTree n (alts j) := by
      intro n; cases n <;> rfl
    rw [e]; show N.L.choice i ars _ = N.L.choice i ars _
    congr 1; funext j
    exact ih j fun π o hs => h (j :: π) o (.alt hs)
  | fail => cases n <;> rfl
  | hole i =>
    cases n with
    | zero =>
      show N.L.choice i [0, 1] _ = N.L.choice i [0, 1] _
      congr 1; funext j; rcases j with _ | _ | j <;> rfl
    | succ n =>
      show N.L.choice i [0, 1] _ = N.L.choice i [0, 1] _
      congr 1; funext j
      rcases j with _ | _ | j
      · exact h [0] none .holeZero
      · exact h [1] _ .holeSucc
      · rfl
  | guard g cn x ih =>
    have e : ∀ n, matchTree n (.guard g cn x) = .guard g cn (matchTree n x) := by
      intro n; cases n <;> rfl
    rw [e]; show N.L.guard g cn _ = N.L.guard g cn _
    rw [ih fun π o hs => h π o (.guard hs)]
  | cut => cases n <;> rfl

/-- **T3 for the matcher: the empty selection is not adequate**: on `zero` the matcher calls its
nullary continuation, and two that differ give different results. -/
theorem emptySel_not_adequate (hL : IsCaseL L G) (hG : IsCaseG G) (n : Nat) :
    ¬ SelAdequate L n .zero fun _ _ => False := by
  intro h
  have := h (fun _ => .zero) (fun _ => .fail) id id (fun _ _ f => f.elim)
  rw [caseL_zero hL hG, caseL_zero hL hG] at this
  exact N.L.noConfusion this

end Cleap.Bridge.V20Adequacy
