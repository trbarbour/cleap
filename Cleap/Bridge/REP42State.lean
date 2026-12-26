import Cleap.Bridge.REP29Fields

/-!
# Cleap.Bridge.REP42State: two states from which everything goes alike (step REP42)

doc/TASK-LEAN-AFTER-692.md; doc/DESIGN.md D24, D33, Q22. A client that runs a piece again finds an environment that
earlier runs have used. This module says when two programs are in states that no later demand can tell apart, without
looking at how they came there.

* `Adds`: a reading puts its new decisions before those that it finds.
* `New`: what two readings add is the same, by place and alternative. So two readings can be compared although the
  events before them differ.
* **`Alike P P' x y D E`**: every sequence of demands of `x` from `D`, and of `y` from `E`, adds the same and ends the
  same. This is kept by demands (`Alike.next`), and it can be composed (`Alike.trans`).
* `beside_free`, `fits_reg`, `fits_run`: a program that uses its own region only, also with names.
-/

namespace Cleap.Trace.Obs.Uses

open KicsLean
open FieldsEnv (demands_append)
open PairEnv (beside_refl)

/-! ## New decisions come first -/

section Adds

/-- A reading with a result has only added decisions. -/
structure Adds {β : Type} (o : DecisionMap → List Bool → Walk β) : Prop where
  more : ∀ {D D' : DecisionMap} {ks r : List Bool} {y : β}, o D ks = .ok y D' r → ∃ n, D' = n ++ D

theorem Adds.ok {β : Type} (z : β) : Adds fun D ks => .ok z D ks :=
  ⟨fun h => by cases h; exact ⟨[], rfl⟩⟩
theorem Adds.bad {β : Type} : Adds fun _ _ => (.bad : Walk β) := ⟨fun h => nomatch h⟩

theorem Adds.atChoice {β : Type} {i : ID} {ars : List Nat} {go : Nat → DecisionMap → List Bool → Walk β}
    (h : ∀ k, Adds (go k)) : Adds fun D ks => Trace.atChoice i ars D ks go where
  more {D D' ks r y} h' := by
    change Trace.atChoice i ars D ks go = _ at h'
    unfold Trace.atChoice at h'
    cases hl : D.lookup i with
    | some d =>
      rw [hl] at h'
      dsimp only at h'
      cases hp : d.pick ars with
      | none => rw [hp] at h'; cases h'
      | some k => rw [hp] at h'; exact (h k).more h'
    | none =>
      rw [hl] at h'
      dsimp only at h'
      cases ht : isTwo ars with
      | false => rw [ht] at h'; cases h'
      | true =>
        rw [ht] at h'
        cases ks with
        | nil => cases h'
        | cons k ks =>
          obtain ⟨n, hn⟩ := (h _).more h'
          exact ⟨n ++ [(i, dec k)], by rw [hn, List.append_assoc]; rfl⟩

theorem Adds.bind {β γ : Type} {o : DecisionMap → List Bool → Walk β} {f : β → DecisionMap → List Bool → Walk γ}
    (ho : Adds o) (hf : ∀ y, Adds (f y)) : Adds fun D ks => (o D ks).bind f where
  more {D D' ks r y} h := by
    change (o D ks).bind f = _ at h
    cases hr : o D ks with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at h; cases h
    | ok z D₁ r₁ =>
      rw [hr] at h
      obtain ⟨n, rfl⟩ := ho.more hr
      obtain ⟨m, rfl⟩ := (hf z).more h
      exact ⟨m ++ n, (List.append_assoc ..).symm⟩

theorem walkBit_adds : ∀ x : Bool.L, Adds (walkBit x)
  | .false => .ok _
  | .true => .ok _
  | .choice _ _ alts => .atChoice fun k => walkBit_adds (alts k)
  | .fail => .bad
  | .hole _ => .bad
  | .guard _ _ _ => .bad
  | .cut => .bad

theorem walkPair_adds {α β : Type} : ∀ x : Pair.L α β, Adds (walkPair x)
  | .mk _ _ => .ok _
  | .choice _ _ alts => .atChoice fun k => walkPair_adds (alts k)
  | .fail => .bad
  | .hole _ => .bad
  | .guard _ _ _ => .bad
  | .cut => .bad

theorem walk_adds : (a : Ty) → (x : L a) → Adds (walk a x)
  | .bit, x => walkBit_adds x
  | .pair _ _, x => walkPair_adds x

theorem under_adds : {a : Ty} → (l : Leaf a) → (y : Head a) → Adds (under l y)
  | _, .bit, _ => .ok _
  | .pair a _, .fst l, y => .bind (walk_adds a y.1) (under_adds l)
  | .pair _ b, .snd l, y => .bind (walk_adds b y.2) (under_adds l)

theorem demands_adds {a : Ty} : ∀ (ls : List (Leaf a)) (x : L a), Adds (demands ls x)
  | [], _ => .ok _
  | l :: ls, x => .bind (.bind (walk_adds a x) (under_adds l)) fun _ => .bind (demands_adds ls x) fun _ => .ok _

end Adds

/-! ## Readings that add the same -/

section Alike

variable {a : Ty} {P P' P'' : ID → Option Nat} {D E F D' E' : DecisionMap}

/-- `D'` and `E'` have the same new events, after `D` and after `E`. -/
def New (P P' : ID → Option Nat) (D E D' E' : DecisionMap) : Prop :=
  ∃ n n' : DecisionMap, D' = n ++ D ∧ E' = n' ++ E ∧ n.map (decisionView P) = n'.map (decisionView P')

theorem New.trans (h : New P P' D E D' E') {D₂ E₂ : DecisionMap} (h' : New P P' D' E' D₂ E₂) : New P P' D E D₂ E₂ := by
  obtain ⟨n, n', rfl, rfl, hn⟩ := h
  obtain ⟨m, m', rfl, rfl, hm⟩ := h'
  exact ⟨m ++ n, m' ++ n', (List.append_assoc ..).symm, (List.append_assoc ..).symm, by
    rw [List.map_append, List.map_append, hn, hm]⟩

theorem New.log (h : New P P' D E D' E') (h₀ : D.map (decisionView P) = E.map (decisionView P')) :
    D'.map (decisionView P) = E'.map (decisionView P') := by
  obtain ⟨n, n', rfl, rfl, hn⟩ := h
  rw [List.map_append, List.map_append, hn, h₀]

/-- **Two values in two states that no sequence of demands tells apart.** -/
def Alike (P P' : ID → Option Nat) (x y : L a) (D E : DecisionMap) : Prop := ∀ (g : List (Leaf a)) (ks : List Bool),
  Like (fun i j => P i = P' j) (fun v D' v' E' => v = v' ∧ New P P' D E D' E') (demands g x D ks) (demands g y E ks)

variable {x y z : L a}

theorem Alike.symm (h : Alike P P' x y D E) : Alike P' P y x E D := fun g ks => by
  have h := h g ks
  revert h
  cases demands g x D ks <;> cases demands g y E ks <;> intro h <;> first | exact h.elim | skip
  · obtain ⟨rfl, rfl, n, n', h₁, h₂, h₃⟩ := h
    exact ⟨rfl, rfl, n', n, h₂, h₁, h₃.symm⟩
  · exact Eq.symm h

theorem Alike.trans (h : Alike P P' x y D E) (h' : Alike P' P'' y z E F) : Alike P P'' x z D F := fun g ks => by
  have h := h g ks
  have h' := h' g ks
  revert h h'
  cases demands g x D ks <;> cases demands g y E ks <;> cases demands g z F ks <;> intro h h' <;>
    first | exact h.elim | exact h'.elim | skip
  · obtain ⟨rfl, rfl, n, n', rfl, rfl, h₃⟩ := h
    obtain ⟨rfl, rfl, m, m', h₁, rfl, h₄⟩ := h'
    cases List.append_cancel_right h₁
    exact ⟨rfl, rfl, n, m', rfl, rfl, h₃.trans h₄⟩
  · exact Eq.trans h h'

/-- **After the same demands the two are alike again.** -/
theorem Alike.next (h : Alike P P' x y D E) (g : List (Leaf a)) (ks : List Bool) :
    Like (fun i j => P i = P' j) (fun v D' v' E' => v = v' ∧ New P P' D E D' E' ∧ Alike P P' x y D' E')
      (demands g x D ks) (demands g y E ks) := by
  have h₁ := h g ks
  cases hr : demands g x D ks <;> cases hr' : demands g y E ks <;> rw [hr, hr'] at h₁ <;>
    first | exact h₁.elim | exact h₁ | skip
  rename_i vs D₁ r vs' E₁ r'
  obtain ⟨rfl, rfl, hn⟩ := h₁
  refine ⟨rfl, rfl, hn, fun t js => ?_⟩
  obtain ⟨⟨w, hw, m₁⟩, _, _⟩ := demands_ends g x hr
  obtain ⟨⟨w', hw', m₂⟩, _, _⟩ := demands_ends g y hr'
  cases List.append_cancel_right (hw.symm.trans hw')
  have T := h (g ++ t) (w ++ js)
  rw [demands_append, demands_append, m₁, m₂] at T
  change Like _ _ ((demands t x D₁ js).bind _) ((demands t y E₁ js).bind _) at T
  cases ht : demands t x D₁ js <;> cases ht' : demands t y E₁ js <;> rw [ht, ht'] at T <;>
    first | exact T.elim | exact T | skip
  obtain ⟨hk, hv, n, n', hD, hE, hN⟩ := T
  obtain ⟨m, rfl⟩ := (demands_adds t x).more ht
  obtain ⟨m', rfl⟩ := (demands_adds t y).more ht'
  obtain ⟨p, p', rfl, rfl, hp⟩ := hn
  rw [← List.append_assoc] at hD hE
  cases List.append_cancel_right hD
  cases List.append_cancel_right hE
  rw [List.map_append, List.map_append, hp] at hN
  exact ⟨hk, List.append_cancel_left hv, m, m', rfl, rfl, List.append_cancel_right hN⟩

theorem demands_one (l : Leaf a) (x : L a) (D : DecisionMap) (ks : List Bool) :
    demands [l] x D ks = (demand l x D ks).bind fun v D ks => .ok [v] D ks := rfl

/-- The same for one demand. -/
theorem Alike.one (h : Alike P P' x y D E) (l : Leaf a) (ks : List Bool) :
    Like (fun i j => P i = P' j) (fun v D' v' E' => v = v' ∧ New P P' D E D' E' ∧ Alike P P' x y D' E')
      (demand l x D ks) (demand l y E ks) := by
  have h := h.next [l] ks
  rw [demands_one, demands_one] at h
  cases hr : demand l x D ks <;> cases hr' : demand l y E ks <;> rw [hr, hr'] at h <;>
    first | exact h.elim | exact h | skip
  obtain ⟨hk, hv, hn⟩ := h
  exact ⟨hk, (List.cons.inj hv).1, hn⟩

/-- Two values that stay related by a relation that says what is new, are alike. -/
theorem alike_of_sim {N : ID → ID → Prop} {I : DecisionMap → DecisionMap → Prop} (h : SimVal N I a x y)
    (hN : ∀ {i j}, N i j → P i = P' j) (hI : I D E) (hn : ∀ {D' E'}, I D' E' → New P P' D E D' E') :
    Alike P P' x y D E := fun g ks => by
  have h := h.demands g hI ks
  revert h
  cases demands g x D ks <;> cases demands g y E ks <;> intro h <;> first | exact h.elim | skip
  · exact ⟨h.1, h.2.1, hn h.2.2⟩
  · exact hN h

theorem demands_fst {b : Ty} (x : L a) (y : L b) : ∀ (g : List (Leaf a)) (D : DecisionMap) (ks : List Bool),
    demands (g.map .fst) (show L (.pair a b) from Pair.L.mk x y) D ks = demands g x D ks
  | [], _, _ => rfl
  | l :: g, D, ks => by
    show (demand l x D ks).bind _ = (demand l x D ks).bind _
    refine congrArg _ (funext fun v => funext fun D => funext fun ks => ?_)
    show (demands (g.map .fst) _ D ks).bind _ = _
    rw [demands_fst x y g D ks]

/-- Two pairs that are alike have alike first parts. -/
theorem Alike.fst {b : Ty} {x x' : L a} {y y' : L b} (h : Alike (a := .pair a b) P P' (Pair.L.mk x y) (Pair.L.mk x' y') D E) :
    Alike P P' x x' D E := fun g ks => by
  have h := h (g.map .fst) ks
  rw [demands_fst, demands_fst] at h
  exact h

end Alike

/-! ## Programs that use one region -/

section Regions

/-- A choice of the region, for maps that say the same there. -/
theorem beside_free {R : ID → Prop} {D₀ E₀ : DecisionMap} (hT : TwoMap D₀) (h : LookOn R D₀ E₀) {i : ID} (hi : R i) :
    Free (fun i j => i = j ∧ R i) (Beside R D₀ E₀) i := by
  refine ⟨⟨rfl, hi⟩, ?_, ?_, ?_⟩
  · rintro _ _ ⟨l, rfl, rfl, _, _⟩
    exact h.append l i hi
  · rintro _ _ d ⟨l, rfl, rfl, hl, _⟩ hd
    exact two_look (two_append hl hT) hd
  · rintro _ _ ⟨l, rfl, rfl, hl, hR⟩ _ k
    refine ⟨(i, dec k) :: l, rfl, rfl, hl.cons i k, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact hi
    · exact hR e he

/-- The choices of a closed program are in its region. -/
theorem fits_reg {a : Ty} (e : Tm [] a) {F : ID → Prop} {s : Supply} (hF : ∀ i, Reg s 0 (0 + e.sites) i → F i) :
    Fits F e .nil s 0 :=
  fits_of_placed (κ := Unit) (P := fun _ => placeAt e .nil s) (π := fun _ => .nil)
    (fun i _ hi => hF i (reg_of_placeAt (hi ()))) e (fun _ => placeAt_placed e .nil s) .nil

/-- And so are those of a piece with one shared name. -/
theorem fits_run {a c : Ty} (e : Tm [.shared c] a) {F : ID → Prop} {s : Supply} (hF : ∀ i, Under s i → F i) :
    Fits F e (.cons (b := .shared c) () .nil) s 0 :=
  fits_of_placed (κ := Unit) (P := fun _ => placeAt e (.cons (b := .shared c) () .nil) s)
    (π := fun _ => .cons (b := .shared c) () .nil) (fun i _ hi => hF i (under_of_reg (reg_of_placeAt (hi ())))) e
    (fun _ => placeAt_placed e _ s) (.shared .nil)

end Regions

end Cleap.Trace.Obs.Uses
