import Cleap.Bridge.REP29Decide
library_module bridge

/-!
# Cleap.Bridge.REP32Cost: how many choices a reading makes on average (step REP32)

doc/TASK-LEAN-AFTER-625.md; doc/DESIGN.md D24, D33, Q22. A reading asks for choices one after another, and what it asks
for next depends on the map alone. Two orders of the same demands end in the same maps, but may take different numbers of
alternatives for one list. On average they take the same number, from every map.

* `Reading o`: from a map, `o` has its result, or it waits for one choice, whatever else the map says.
* `cost o n D`: the choices that `o` makes from `D`, summed over all `2 ^ n` lists of `n` alternatives. The common
  denominator `2 ^ n` stands for the weights, so branches of unequal depth need no fractions. `Within o n D` says that
  `n` alternatives are always enough.
* `cost_first`: a choice that `o` can't end without may be made first (the conditional reordering).
* **`cost_le`**: if `o'` ends only where `o` does, `o` costs at most as much. If they cost the same, `o'` has its result
  wherever `o` ends: no weight is zero, so an average of zero is zero on every run.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open KicsLean
open PairEnv (Two Traced demands_traced dec_inj)

/-! ## Readings, one choice at a time -/

/-- **What a reading does next depends on the map alone.** -/
structure Reading {β : Type} (o : DecisionMap → List Bool → Walk β) : Prop where
  /-- A result without a choice stays, in every larger map. -/
  done : ∀ {D E D' y r}, o D [] = .ok y D' r → Ext D E → ∀ ks, o E ks = .ok y E ks
  /-- It waits for a choice that is open, and goes on from the map that decides it. -/
  step : ∀ {D i}, o D [] = .need i → D.lookup i = none ∧ ∀ k ks, o D (k :: ks) = o ((i, dec k) :: D) ks
  /-- It waits for that choice in every larger map that leaves it open. -/
  later : ∀ {D E i}, o D [] = .need i → Ext D E → E.lookup i = none → o E [] = .need i

section Laws

variable {β γ : Type}

theorem Reading.ok (z : β) : Reading fun D ks => .ok z D ks where
  done h _ _ := by cases h; rfl
  step h := nomatch h
  later h := nomatch h

theorem Reading.bad : Reading fun _ _ => (.bad : Walk β) where
  done h := nomatch h
  step h := nomatch h
  later h := nomatch h

theorem Reading.atChoice {i : ID} {ars : List Nat} {go : Nat → DecisionMap → List Bool → Walk β}
    (h : ∀ k, Reading (go k)) : Reading fun D ks => Trace.atChoice i ars D ks go where
  done {D E D' y r} h' hE ks := by
    cases hl : D.lookup i with
    | some d =>
      cases hp : d.pick ars with
      | none => simp only [Trace.atChoice, hl, hp] at h'; cases h'
      | some k =>
        simp only [Trace.atChoice, hl, hp] at h'
        simp only [Trace.atChoice, hE _ _ hl, hp]
        exact (h k).done h' hE ks
    | none =>
      cases ht : isTwo ars <;> simp only [Trace.atChoice, hl, ht] at h' <;> cases h'
  step {D j} h' := by
    cases hl : D.lookup i with
    | some d =>
      cases hp : d.pick ars with
      | none => simp only [Trace.atChoice, hl, hp] at h'; cases h'
      | some k =>
        simp only [Trace.atChoice, hl, hp] at h'
        obtain ⟨hj, hs⟩ := (h k).step h'
        refine ⟨hj, fun b ks => ?_⟩
        have : DecisionMap.lookup ((j, dec b) :: D) i = some d := Ext.cons hj _ _ _ hl
        simp only [Trace.atChoice, hl, hp, this]
        exact hs b ks
    | none =>
      cases ht : isTwo ars with
      | false => simp only [Trace.atChoice, hl, ht] at h'; cases h'
      | true =>
        simp only [Trace.atChoice, hl, ht] at h'
        cases h'
        refine ⟨hl, fun b ks => ?_⟩
        simp only [Trace.atChoice, hl, Grows.lookup_cons_self, isTwo_eq ht, pick_dec]
        rfl
  later {D E j} h' hE hj := by
    cases hl : D.lookup i with
    | some d =>
      cases hp : d.pick ars with
      | none => simp only [Trace.atChoice, hl, hp] at h'; cases h'
      | some k =>
        simp only [Trace.atChoice, hl, hp] at h'
        simp only [Trace.atChoice, hE _ _ hl, hp]
        exact (h k).later h' hE hj
    | none =>
      cases ht : isTwo ars with
      | false => simp only [Trace.atChoice, hl, ht] at h'; cases h'
      | true =>
        simp only [Trace.atChoice, hl, ht] at h'
        cases h'
        simp only [Trace.atChoice, hj, ht]

theorem Reading.bind {o : DecisionMap → List Bool → Walk β} {f : β → DecisionMap → List Bool → Walk γ}
    (ho : Reading o) (hf : ∀ y, Reading (f y)) : Reading fun D ks => (o D ks).bind f where
  done {D E D' y r} h hE ks := by
    cases hr : o D [] with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at h; cases h
    | ok z D₁ r₁ =>
      rw [ho.done hr (Ext.refl D)] at h
      show (o E ks).bind f = _
      rw [ho.done hr hE]
      exact (hf z).done h hE ks
  step {D i} h := by
    cases hr : o D [] with
    | need j =>
      rw [hr] at h
      cases h
      exact ⟨(ho.step hr).1, fun k ks => congrArg (Walk.bind · f) ((ho.step hr).2 k ks)⟩
    | bad => rw [hr] at h; cases h
    | ok z D₁ r₁ =>
      rw [ho.done hr (Ext.refl D)] at h
      obtain ⟨hi, hs⟩ := (hf z).step h
      refine ⟨hi, fun k ks => ?_⟩
      show (o D (k :: ks)).bind f = (o _ ks).bind f
      rw [ho.done hr (Ext.refl D), ho.done hr (Ext.cons hi _)]
      exact hs k ks
  later {D E i} h hE hi := by
    cases hr : o D [] with
    | need j =>
      rw [hr] at h
      cases h
      show (o E []).bind f = _
      rw [ho.later hr hE hi]
      rfl
    | bad => rw [hr] at h; cases h
    | ok z D₁ r₁ =>
      rw [ho.done hr (Ext.refl D)] at h
      show (o E []).bind f = _
      rw [ho.done hr hE]
      exact (hf z).later h hE hi

end Laws

theorem walkBit_reading : ∀ x : Bool.L, Reading (walkBit x)
  | .false => .ok _
  | .true => .ok _
  | .choice _ _ alts => .atChoice fun k => walkBit_reading (alts k)
  | .fail => .bad
  | .hole _ => .bad
  | .guard _ _ _ => .bad
  | .cut => .bad

theorem walkPair_reading {α β : Type} : ∀ x : Pair.L α β, Reading (walkPair x)
  | .mk _ _ => .ok _
  | .choice _ _ alts => .atChoice fun k => walkPair_reading (alts k)
  | .fail => .bad
  | .hole _ => .bad
  | .guard _ _ _ => .bad
  | .cut => .bad

theorem walk_reading : (a : Ty) → (x : L a) → Reading (walk a x)
  | .bit, x => walkBit_reading x
  | .pair _ _, x => walkPair_reading x

theorem under_reading : {a : Ty} → (l : Leaf a) → (y : Head a) → Reading (under l y)
  | _, .bit, _ => .ok _
  | .pair a _, .fst l, y => .bind (walk_reading a y.1) (under_reading l)
  | .pair _ b, .snd l, y => .bind (walk_reading b y.2) (under_reading l)

theorem demand_reading {a : Ty} (l : Leaf a) (x : L a) : Reading (demand l x) :=
  .bind (walk_reading a x) (under_reading l)

theorem demands_reading {a : Ty} : ∀ (ls : List (Leaf a)) (x : L a), Reading (demands ls x)
  | [], _ => .ok _
  | l :: ls, x => .bind (demand_reading l x) fun _ => .bind (demands_reading ls x) fun _ => .ok _

/-! ## Maps that say the same -/

theorem two_cons {D : DecisionMap} (h : Two D) (i : ID) (k : Bool) : Two ((i, dec k) :: D) := fun j d hj => by
  by_cases hij : j = i
  · subst hij
    exact ⟨k, (Option.some.inj ((Grows.lookup_cons_self ..).symm.trans hj)).symm⟩
  · exact h j d ((Grows.lookup_cons_ne hij _ _).symm.trans hj)

theorem lookup_cons_congr {D E : DecisionMap} (h : ∀ j, D.lookup j = E.lookup j) (e : ID × Decision) (j : ID) :
    DecisionMap.lookup (e :: D) j = DecisionMap.lookup (e :: E) j :=
  LookOn.cons (R := fun _ => True) (fun i _ => h i) e j trivial

/-- Two decisions in either order. -/
theorem lookup_swap {i j : ID} (hij : i ≠ j) (d d' : Decision) (D : DecisionMap) (m : ID) :
    DecisionMap.lookup ((i, d) :: (j, d') :: D) m = DecisionMap.lookup ((j, d') :: (i, d) :: D) m := by
  by_cases hi : m = i
  · subst hi
    rw [Grows.lookup_cons_self, Grows.lookup_cons_ne hij, Grows.lookup_cons_self]
  · rw [Grows.lookup_cons_ne hi]
    by_cases hj : m = j
    · subst hj
      rw [Grows.lookup_cons_self, Grows.lookup_cons_self]
    · rw [Grows.lookup_cons_ne hj, Grows.lookup_cons_ne hj, Grows.lookup_cons_ne hi]

/-! ## The cost -/

section Cost

variable {β γ : Type}

/-- The reading has its result, without a choice. -/
def Done (o : DecisionMap → List Bool → Walk β) (D : DecisionMap) : Prop := ∃ y, ∀ ks, o D ks = .ok y D ks

/-- **The choices made from `D`, summed over all lists of `n` alternatives.** A choice at depth `m` is on the way of
`2 ^ (n - m)` of them. -/
def cost (o : DecisionMap → List Bool → Walk β) : Nat → DecisionMap → Nat
  | 0, _ => 0
  | n + 1, D => match o D [] with
    | .need i => 2 ^ (n + 1) + (cost o n ((i, dec false) :: D) + cost o n ((i, dec true) :: D))
    | _ => 0

/-- From `D` every run has its result after at most `n` choices. -/
def Within (o : DecisionMap → List Bool → Walk β) : Nat → DecisionMap → Prop
  | 0, D => Done o D
  | n + 1, D => Done o D ∨ ∃ i, o D [] = .need i ∧ ∀ k, Within o n ((i, dec k) :: D)

variable {o : DecisionMap → List Bool → Walk β} {o' : DecisionMap → List Bool → Walk γ} {D E : DecisionMap} {n : Nat}
  {i : ID}

theorem Done.of_ok (ho : Reading o) {y : β} {D' : DecisionMap} {r : List Bool} (h : o D [] = .ok y D' r) : Done o D :=
  ⟨y, ho.done h (Ext.refl D)⟩

theorem Done.mono (ho : Reading o) (h : Done o D) (hE : Ext D E) : Done o E :=
  let ⟨y, h⟩ := h
  ⟨y, ho.done (h []) hE⟩

theorem Done.not_need (h : Done o D) : o D [] ≠ .need i := fun e => by
  obtain ⟨y, h⟩ := h
  rw [h] at e
  cases e

theorem cost_done (h : Done o D) : ∀ n, cost o n D = 0
  | 0 => rfl
  | _ + 1 => by obtain ⟨y, h⟩ := h; unfold cost; rw [h]

theorem cost_need (h : o D [] = .need i) (n : Nat) :
    cost o (n + 1) D = 2 ^ (n + 1) + (cost o n ((i, dec false) :: D) + cost o n ((i, dec true) :: D)) := by
  conv => lhs; unfold cost
  rw [h]

theorem Within.need (hw : Within o (n + 1) D) (h : o D [] = .need i) (k : Bool) : Within o n ((i, dec k) :: D) := by
  rcases hw with hd | ⟨j, hj, hw⟩
  · exact (hd.not_need h).elim
  · cases hj.symm.trans h
    exact hw k

theorem Within.succ : ∀ {n : Nat} {D : DecisionMap}, Within o n D → Within o (n + 1) D
  | 0, _, h => .inl h
  | _ + 1, _, .inl h => .inl h
  | _ + 1, _, .inr ⟨i, hi, h⟩ => .inr ⟨i, hi, fun k => (h k).succ⟩

theorem Within.le {m : Nat} (h : Within o n D) (hm : n ≤ m) : Within o m D := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- Only the decisions matter, not their order in the map. -/
theorem same_look (ho : Reading o) (h : ∀ j, D.lookup j = E.lookup j) :
    (Done o D → Done o E) ∧ ∀ i, o D [] = .need i → o E [] = .need i := by
  have hE : Ext D E := fun j d hj => (h j).symm.trans hj
  exact ⟨fun hd => hd.mono ho hE, fun i hi => ho.later hi hE ((h i).symm.trans (ho.step hi).1)⟩

theorem Within.look (ho : Reading o) : ∀ {n : Nat} {D E : DecisionMap}, (∀ j, D.lookup j = E.lookup j) →
    Within o n D → Within o n E
  | 0, _, _, h, hw => (same_look ho h).1 hw
  | _ + 1, _, _, h, .inl hd => .inl ((same_look ho h).1 hd)
  | _ + 1, _, _, h, .inr ⟨i, hi, hw⟩ =>
    .inr ⟨i, (same_look ho h).2 i hi, fun k => (hw k).look ho (lookup_cons_congr h _)⟩

theorem cost_look (ho : Reading o) : ∀ {n : Nat} {D E : DecisionMap}, (∀ j, D.lookup j = E.lookup j) →
    Within o n D → cost o n D = cost o n E
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, h, .inl hd => (cost_done hd _).trans (cost_done ((same_look ho h).1 hd) _).symm
  | n + 1, _, _, h, .inr ⟨i, hi, hw⟩ => by
    rw [cost_need hi, cost_need ((same_look ho h).2 i hi), cost_look ho (lookup_cons_congr h _) (hw false),
      cost_look ho (lookup_cons_congr h _) (hw true)]

/-- **A choice that the reading can't end without may be made first**, at the same cost. The reading itself may make it
later, on different runs at different depths. -/
theorem cost_first (ho : Reading o) : ∀ {n : Nat} {D : DecisionMap}, Two D → Within o n D → D.lookup i = none →
    (∀ E, Two E → Ext D E → Done o E → E.lookup i ≠ none) → ∃ m, n = m + 1 ∧ (∀ k, Within o m ((i, dec k) :: D)) ∧
      cost o n D = 2 ^ n + (cost o m ((i, dec false) :: D) + cost o m ((i, dec true) :: D))
  | 0, D, hT, hw, hi, hd => (hd D hT (Ext.refl D) hw hi).elim
  | _ + 1, D, hT, .inl hw, hi, hd => (hd D hT (Ext.refl D) hw hi).elim
  | n + 1, D, hT, .inr ⟨j, hj, hw⟩, hi, hd => by
    refine ⟨n, rfl, ?_⟩
    by_cases hij : j = i
    · subst hij
      exact ⟨hw, cost_need hj n⟩
    · have hjD := (ho.step hj).1
      have open_ : ∀ k, DecisionMap.lookup ((j, dec k) :: D) i = none := fun k =>
        (Grows.lookup_cons_ne (Ne.symm hij) _ _).trans hi
      have ih := fun k => cost_first ho (two_cons hT j k) (hw k) (open_ k) fun E hT hE => hd E hT ((Ext.cons hjD _).trans hE)
      obtain ⟨m, rfl, w₀, c₀⟩ := ih false
      obtain ⟨m', hm, w₁, c₁⟩ := ih true
      cases hm
      have wait : ∀ k, o ((i, dec k) :: D) [] = .need j := fun k =>
        ho.later hj (Ext.cons hi _) ((Grows.lookup_cons_ne hij _ _).trans hjD)
      have sw := fun k b : Bool => lookup_swap (Ne.symm hij) (dec k) (dec b) D
      refine ⟨fun k => .inr ⟨j, wait k, fun b => ?_⟩, ?_⟩
      · cases b
        · exact (w₀ k).look ho (sw k false)
        · exact (w₁ k).look ho (sw k true)
      · rw [cost_need hj, c₀, c₁, cost_need (wait false), cost_need (wait true), cost_look ho (sw false false) (w₀ _),
          cost_look ho (sw true false) (w₀ _), cost_look ho (sw false true) (w₁ _), cost_look ho (sw true true) (w₁ _),
          Nat.pow_succ 2 (m + 1)]
        omega

/-- **The averages of two readings.** If `o'` ends only where `o` has its result, `o` costs at most as much from `D`.
If both cost the same, `o'` has its result where a run of `o` ends. -/
theorem cost_le (ho : Reading o) (ho' : Reading o') : ∀ {n : Nat} {D : DecisionMap}, Two D → Within o n D →
    Within o' n D → (∀ E, Two E → Ext D E → Done o' E → Done o E) → cost o n D ≤ cost o' n D ∧
      (cost o n D = cost o' n D → ∀ {u y D' r}, o D u = .ok y D' r → Done o' D') := by
  have ended : ∀ {n : Nat} {D : DecisionMap}, Done o D → Within o' n D → cost o n D ≤ cost o' n D ∧
      (cost o n D = cost o' n D → ∀ {u y D' r}, o D u = .ok y D' r → Done o' D') := fun {n D} hd hw' => by
    rw [cost_done hd]
    refine ⟨Nat.zero_le _, fun h u y D' r hu => ?_⟩
    obtain ⟨z, hz⟩ := hd
    rw [hz] at hu
    cases hu
    match n, hw', h with
    | 0, hw', _ => exact hw'
    | _ + 1, .inl hw', _ => exact hw'
    | n + 1, .inr ⟨i, hi, _⟩, h =>
      rw [cost_need hi] at h
      have := Nat.pow_pos (n := n + 1) (show 0 < 2 by decide)
      exfalso
      omega
  intro n
  induction n with
  | zero => exact fun _ hw hw' _ => ended hw hw'
  | succ n ih =>
    intro D hT hw hw' h
    rcases hw with hd | ⟨i, hi, hw⟩
    · exact ended hd hw'
    obtain ⟨hiD, hs⟩ := ho.step hi
    obtain ⟨m, hm, w, c⟩ := cost_first ho' hT hw' hiD fun E hT hE hd hl => (h E hT hE hd).not_need (ho.later hi hE hl)
    cases hm
    have ih := fun k => ih (two_cons hT i k) (hw k) (w k) fun E hT hE => h E hT ((Ext.cons hiD _).trans hE)
    have l₀ := (ih false).1
    have l₁ := (ih true).1
    rw [cost_need hi, c]
    refine ⟨by omega, fun he u y D' r hu => ?_⟩
    match u, hu with
    | [], hu => rw [hi] at hu; cases hu
    | false :: u, hu => exact (ih false).2 (by omega) ((hs _ _).symm.trans hu)
    | true :: u, hu => exact (ih true).2 (by omega) ((hs _ _).symm.trans hu)

/-! ## Two readings at one pace -/

/-- For each list both take the same number of alternatives, or both wait. -/
def Pace (o : DecisionMap → List Bool → Walk β) (o' : DecisionMap → List Bool → Walk γ) (D E : DecisionMap) : Prop :=
  ∀ ks, Like (fun _ _ => True) (fun _ _ _ _ => True) (o D ks) (o' E ks)

theorem Pace.symm (h : Pace o o' D E) : Pace o' o E D := fun ks => (h ks).symm

theorem Pace.trans {δ : Type} {o'' : DecisionMap → List Bool → Walk δ} {F : DecisionMap} (h : Pace o o' D E)
    (h' : Pace o' o'' E F) : Pace o o'' D F := fun ks => by
  have h := h ks
  have h' := h' ks
  revert h h'
  cases o D ks <;> cases o' E ks <;> cases o'' F ks <;> intro h h' <;>
    first | exact h.elim | exact h'.elim | trivial | exact ⟨h.1.trans h'.1, trivial⟩

/-- Both have their result, or both wait, and after the next alternative they are at one pace again. -/
theorem Pace.cases (ho : Reading o) (ho' : Reading o') (h : Pace o o' D E) : (Done o D ∧ Done o' E) ∨
    ∃ i j, o D [] = .need i ∧ o' E [] = .need j ∧ ∀ k, Pace o o' ((i, dec k) :: D) ((j, dec k) :: E) := by
  have h₀ := h []
  cases hr : o D [] with
  | bad => rw [hr] at h₀; exact h₀.elim
  | ok y D' r =>
    cases hr' : o' E [] with
    | ok y' E' r' => exact .inl ⟨.of_ok ho hr, .of_ok ho' hr'⟩
    | need j => rw [hr, hr'] at h₀; exact h₀.elim
    | bad => rw [hr, hr'] at h₀; exact h₀.elim
  | need i =>
    cases hr' : o' E [] with
    | ok y' E' r' => rw [hr, hr'] at h₀; exact h₀.elim
    | bad => rw [hr, hr'] at h₀; exact h₀.elim
    | need j =>
      refine .inr ⟨i, j, rfl, rfl, fun k ks => ?_⟩
      have := h (k :: ks)
      rwa [(ho.step hr).2, (ho'.step hr').2] at this

theorem Pace.of_done (hd : Done o D) (hd' : Done o' E) : Pace o o' D E := fun ks => by
  obtain ⟨y, h⟩ := hd
  obtain ⟨y', h'⟩ := hd'
  rw [h, h']
  exact ⟨rfl, trivial⟩

theorem Pace.of_need (ho : Reading o) (ho' : Reading o') {j : ID} (hi : o D [] = .need i) (hj : o' E [] = .need j)
    (h : ∀ k, Pace o o' ((i, dec k) :: D) ((j, dec k) :: E)) : Pace o o' D E
  | [] => by rw [hi, hj]; trivial
  | k :: ks => by rw [(ho.step hi).2, (ho'.step hj).2]; exact h k ks

/-- **At one pace they cost the same.** -/
theorem Pace.cost (ho : Reading o) (ho' : Reading o') : ∀ (n : Nat) {D E : DecisionMap}, Pace o o' D E →
    cost o n D = cost o' n E
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    rcases h.cases ho ho' with ⟨hd, hd'⟩ | ⟨i, j, hi, hj, h⟩
    · rw [cost_done hd, cost_done hd']
    · rw [cost_need hi, cost_need hj, (h false).cost ho ho' n, (h true).cost ho ho' n]

/-- What ends within `n` choices still does at one pace. -/
theorem Pace.within (ho : Reading o) (ho' : Reading o') : ∀ {n : Nat} {D E : DecisionMap}, Pace o o' D E →
    Within o n D → Within o' n E
  | 0, _, _, h, hw => by
    rcases h.cases ho ho' with ⟨_, hd⟩ | ⟨_, _, hi, _⟩
    · exact hd
    · exact (hw.not_need hi).elim
  | _ + 1, _, _, h, hw => by
    rcases h.cases ho ho' with ⟨_, hd⟩ | ⟨_, j, hi, hj, h⟩
    · exact .inl hd
    · exact .inr ⟨j, hj, fun k => (h k).within ho ho' (hw.need hi k)⟩

theorem Pace.look (ho : Reading o) : ∀ {n : Nat} {D E : DecisionMap}, (∀ j, D.lookup j = E.lookup j) → Within o n D →
    Pace o o D E
  | 0, _, _, h, hw => .of_done hw ((same_look ho h).1 hw)
  | _ + 1, _, _, h, .inl hd => .of_done hd ((same_look ho h).1 hd)
  | _ + 1, _, _, h, .inr ⟨i, hi, hw⟩ =>
    .of_need ho ho hi ((same_look ho h).2 i hi) fun k => .look ho (lookup_cons_congr h _) (hw k)

end Cost

/-! ## Demands end -/

/-- A finite tree of runs, none an error, gives a bound. -/
theorem within_shape {β : Type} {o : DecisionMap → List Bool → Walk β} (ho : Reading o) : ∀ (s : Shape β)
    {D : DecisionMap}, (∀ ks, o D ks = s.run ks) → (∀ ks, o D ks ≠ .bad) → ∃ n, Within o n D
  | .ok y D', D, h, _ => ⟨0, .of_ok ho (h [])⟩
  | .bad, D, h, hb => (hb [] (h [])).elim
  | .need i s₀ s₁, D, h, hb => by
    have hi : o D [] = .need i := h []
    have hs := (ho.step hi).2
    obtain ⟨n₀, w₀⟩ := within_shape ho s₀ (D := (i, dec false) :: D) (fun ks => (hs _ _).symm.trans (h (false :: ks)))
      fun ks e => hb (false :: ks) ((hs _ _).trans e)
    obtain ⟨n₁, w₁⟩ := within_shape ho s₁ (D := (i, dec true) :: D) (fun ks => (hs _ _).symm.trans (h (true :: ks)))
      fun ks e => hb (true :: ks) ((hs _ _).trans e)
    exact ⟨max n₀ n₁ + 1, .inr ⟨i, hi, fun | false => w₀.le (Nat.le_max_left ..) | true => w₁.le (Nat.le_max_right ..)⟩⟩

theorem demands_within {a : Ty} (ls : List (Leaf a)) (x : L a) {D : DecisionMap} (hb : ∀ ks, demands ls x D ks ≠ .bad) :
    ∃ n, Within (demands ls x) n D := within_shape (demands_reading ls x) (allRuns ls x D) (demands_run ls x D) hb

/-- **The conditional reordering**: from any map, the same demands in two orders cost the same on average. For one list of
alternatives they may differ. -/
theorem cost_again {a : Ty} {g t : List (Leaf a)} (x : L a) (hgt : ∀ l ∈ g, l ∈ t) (htg : ∀ l ∈ t, l ∈ g) {n : Nat}
    {D : DecisionMap} (hT : Two D) (hg : Within (demands g x) n D) (ht : Within (demands t x) n D) :
    cost (demands g x) n D = cost (demands t x) n D := by
  have known : ∀ {g t : List (Leaf a)}, (∀ l ∈ t, l ∈ g) → ∀ E, Done (demands g x) E → Done (demands t x) E :=
    fun h _ ⟨_, hd⟩ => demands_known fun l hl => settled_of_ok (hd []) l (h l hl)
  exact Nat.le_antisymm (cost_le (demands_reading g x) (demands_reading t x) hT hg ht fun E _ _ => known hgt E).1
    (cost_le (demands_reading t x) (demands_reading g x) hT ht hg fun E _ _ => known htg E).1

/-- So there is a run with a result. -/
theorem Within.run {β : Type} {o : DecisionMap → List Bool → Walk β} (ho : Reading o) : ∀ {n : Nat} {D : DecisionMap},
    Within o n D → ∃ u y D', o D u = .ok y D' []
  | 0, _, ⟨y, h⟩ => ⟨[], y, _, h []⟩
  | _ + 1, _, .inl ⟨y, h⟩ => ⟨[], y, _, h []⟩
  | _ + 1, _, .inr ⟨_, hi, hw⟩ =>
    let ⟨u, y, D', h⟩ := (hw false).run ho
    ⟨false :: u, y, D', ((ho.step hi).2 _ _).trans h⟩

end Cleap.Trace.Obs.FieldsEnv
