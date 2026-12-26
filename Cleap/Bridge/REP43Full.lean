import Cleap.Bridge.REP32Fields

/-!
# Cleap.Bridge.REP43Full: which orders are enough, with those that ask for every field (step REP43)

doc/TASK-LEAN-AFTER-692.md; doc/DESIGN.md D24, D33, Q22. An order asks for some fields `g`, the result, and more fields
`t`. Step REP29 left out the orders that ask for every field after the result, because they follow from the others. But
such an order can stand in for others: it says as much as two shorter ones.

After the result either the environment is in one state in both programs, or a field `m` is known in both (`one_known`).
In the second case `m` can be put into an order or taken out of it, and nothing changes (`Known.without`). So an order is
decided as soon as, for each field `m` that is left, some tested order is the same apart from `m`.

* **`enough`** computes this condition for a family of orders, and **`enough_client`** says that such a family decides
  every client. This holds for bits in any nesting.

The laws about a known field are also in step REP38, which wasn't merged when this step began.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Adaptive

open KicsLean

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

/-! ## Two states after the result -/

/-- The fields `t` tell nothing apart from the maps `D` and `E`. -/
def At (d : Tm [] c) (P P' : ID → Option Nat) (D E : DecisionMap) (t : List (Leaf c)) : Prop :=
  ∀ r, LikeLog P P' (demands t (copy d 0 []) D r) (demands t (copy d 0 []) E r)

/-- The field `m` is known in both, with one value. -/
def Known (d : Tm [] c) (D E : DecisionMap) (m : Leaf c) : Prop :=
  ∃ v, Settled (copy d 0 []) m v D ∧ Settled (copy d 0 []) m v E

theorem putAt_inj {v w : Bool} : ∀ {n : Nat} {vs ws : List Bool}, putAt v n vs = putAt w n ws →
    (n ≤ vs.length → n ≤ ws.length → v = w) ∧ (v = w → vs = ws)
  | 0, _, _, h => ⟨fun _ _ => (List.cons.inj h).1, fun _ => (List.cons.inj h).2⟩
  | _ + 1, [], [], _ => ⟨fun h => (Nat.not_succ_le_zero _ h).elim, fun _ => rfl⟩
  | n + 1, [], y :: ys, h => by
    cases n <;> cases ys <;> exact nomatch (List.cons.inj h).2
  | n + 1, x :: xs, [], h => by
    cases n <;> cases xs <;> exact nomatch (List.cons.inj h).2
  | n + 1, x :: xs, y :: ys, h => by
    obtain ⟨hx, h⟩ := List.cons.inj h
    have ih := putAt_inj h
    exact ⟨fun h₁ h₂ => ih.1 (Nat.le_of_succ_le_succ h₁) (Nat.le_of_succ_le_succ h₂), fun hv => by rw [hx, ih.2 hv]⟩

theorem demands_length {a : Ty} {x : L a} : ∀ {g : List (Leaf a)} {D D' : DecisionMap} {ks r vs : List Bool},
    demands g x D ks = .ok vs D' r → vs.length = g.length
  | [], _, _, _, _, _, h => by cases h; rfl
  | l :: g, D, D', ks, r, vs, h => by
    change (demand l x D ks).bind _ = _ at h
    cases hr : demand l x D ks with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at h; cases h
    | ok v D₁ r₁ =>
      rw [hr] at h
      change (demands g x D₁ r₁).bind _ = _ at h
      cases hr' : demands g x D₁ r₁ with
      | need i => rw [hr'] at h; cases h
      | bad => rw [hr'] at h; cases h
      | ok ws D₂ r₂ =>
        rw [hr'] at h
        cases h
        exact congrArg (· + 1) (demands_length hr')

section State

variable {P P' : ID → Option Nat} {D E : DecisionMap} {m : Leaf c}

/-- **A field that is known in both can be put into an order.** -/
theorem Known.put (h : Known d D E m) {g t : List (Leaf c)} (hs : At d P P' D E (g ++ t)) :
    At d P P' D E (g ++ m :: t) := fun r =>
  let ⟨_, h₁, h₂⟩ := h
  like_skip h₁ h₂ (hs r)

/-- **It can be taken out of an order.** -/
theorem Known.take (h : Known d D E m) {g t : List (Leaf c)} (hs : At d P P' D E (g ++ m :: t)) :
    At d P P' D E (g ++ t) := fun r => by
  obtain ⟨v, h₁, h₂⟩ := h
  have T := hs r
  rw [demands_skip g t h₁, demands_skip g t h₂] at T
  revert T
  cases demands (g ++ t) (copy d 0 []) D r <;> cases demands (g ++ t) (copy d 0 []) E r <;> intro T <;>
    first | exact T.elim | exact T | exact ⟨T.1, (putAt_inj T.2.1).2 rfl, T.2.2⟩

/-- Two values of a field that both programs know are one value, if any order with it has a test. -/
theorem known_of (hT : TwoMap D) {v w : Bool} (h₁ : Settled (copy d 0 []) m v D) (h₂ : Settled (copy d 0 []) m w E)
    {s : List (Leaf c)} (hm : m ∈ s) (hs : At d P P' D E s) : Known d D E m := by
  obtain ⟨g, t, rfl⟩ := List.append_of_mem hm
  obtain ⟨n, W⟩ := demands_within (g ++ t) (copy d 0 []) (D := D) fun ks =>
    (env_local (E := D) hT (fun _ _ => rfl) (g ++ t) ks).left
  obtain ⟨q, vs, D', hq⟩ := W.run (demands_reading (g ++ t) (copy d 0 []))
  have T := hs q
  rw [demands_skip g t h₁, demands_skip g t h₂, hq] at T
  cases hq' : demands (g ++ t) (copy d 0 []) E q with
  | need i => rw [hq'] at T; exact T.elim
  | bad => rw [hq'] at T; exact T.elim
  | ok ws E' r' =>
    rw [hq'] at T
    have len : ∀ {vs : List Bool}, vs.length = (g ++ t).length → g.length ≤ vs.length := fun h => by
      rw [h, List.length_append]; exact Nat.le_add_right ..
    cases (putAt_inj T.2.1).1 (len (demands_length hq)) (len (demands_length hq'))
    exact ⟨v, h₁, h₂⟩

end State

/-- **After the result nothing more tells the programs apart, or a field is known in both.** This is what steps REP29 and
REP32 say of the runs: if the result agrees after `g`, and after `g` and any other field, then a later order `t` agrees
as soon as it does at all pairs of states in which a field that isn't in `g` is known. -/
theorem one_known {g t : List (Leaf c)} (h₀ : SameOn d e e' (order g []))
    (first : ∀ l, l ∉ g → SameOn d e e' (order (g ++ [l]) []))
    (known : ∀ {D E : DecisionMap} {m : Leaf c}, m ∉ g → TwoMap D → (∃ v, Settled (copy d 0 []) m v D) →
      (∃ v, Settled (copy d 0 []) m v E) →
      (∀ s, SameOn d e e' (order g s) → At d (placeOf (pack d e)) (placeOf (pack d e')) D E s) →
      At d (placeOf (pack d e)) (placeOf (pack d e')) D E t) : SameOn d e e' (order g t) := by
  have split : ∀ t : List (Leaf c), order g t = (g.map field ++ [res]) ++ t.map field := fun t => by
    rw [List.append_assoc]; rfl
  rw [split]
  refine extend (g := g.map field ++ [res]) (t := t.map field) (x := both d e) (x' := both d e') h₀
    fun {u vs D E} h₁ h₂ hlog r => ?_
  have aft : ∀ s, SameOn d e e' (order g s) → At d (placeOf (pack d e)) (placeOf (pack d e')) D E s := fun s hs r => by
    rw [split] at hs
    have := after (g := g.map field ++ [res]) (t := s.map field) (x := both d e) (x' := both d e') hs h₁ h₂ r
    rwa [both_env, both_env] at this
  -- The state after the fields `g`, and the run of each piece from there.
  have state : ∀ {e : Tm [.shared c] .bit} {D : DecisionMap} {ws : List Bool},
      demands (g.map field ++ [res]) (both d e) [] u = .ok ws D [] →
      ∃ D₀ s us y, demands g (copy d 0 []) [] u = .ok us D₀ s ∧ get d e D₀ s = .ok y D [] := by
    intro e D ws h
    rw [demands_append, both_env] at h
    cases hr : demands g (copy d 0 []) [] u with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at h; cases h
    | ok us D₀ s =>
      rw [hr] at h
      change (((get d e D₀ s).bind _).bind _) = _ at h
      cases hr' : get d e D₀ s with
      | need i => rw [hr'] at h; cases h
      | bad => rw [hr'] at h; cases h
      | ok y D₁ s₁ =>
        rw [hr'] at h
        cases h
        exact ⟨D₀, s, us, y, rfl, hr'⟩
  obtain ⟨D₀, s, us, y, k, hy⟩ := state h₁
  obtain ⟨_, _, _, y', k', hy'⟩ := state h₂
  rw [k] at k'
  cases k'
  have hT := env_two k
  obtain ⟨⟨w, _, hw⟩, _, _⟩ := demands_ends g _ k
  have hw := hw []
  have from₀ : ∀ {t : List (Leaf (.pair c .bit))}, SameOn d e e' (g.map field ++ t) → ∀ r,
      LikeLog (placeOf (pack d e)) (placeOf (pack d e')) (demands t (both d e) D₀ r) (demands t (both d e') D₀ r) :=
    fun ht => after ht ((both_env ..).trans hw) ((both_env ..).trans hw)
  have G : ∀ m ∈ g, Done (ask d m) D₀ := fun m hm =>
    let ⟨v, hv⟩ := settled_of_ok k m hm
    ⟨v, hv D₀ (Ext.refl _)⟩
  have F := follow (g := g) s hT hT (fun _ _ => rfl) G (LikeLog.pace (pace_res (from₀ h₀)))
    (fun m hm => askGet_pace (LikeLog.pace (from₀ (t := [field m, res]) (by
      have := first m hm
      rwa [order, List.map_append, List.append_assoc] at this)))) hy hy'
  have twoD : TwoMap D := (piece_touches e hT (fun l hl => settled_of_ok k l hl) hy).1
  rw [both_env, both_env]
  rcases F with hDE | ⟨m, hm, ⟨v, kD⟩, ⟨w, kE⟩⟩
  · exact like_env env_place twoD hDE hlog t r
  · exact known hm twoD ⟨v, (demand_ends m _ (kD [])).settled⟩ ⟨w, (demand_ends m _ (kE [])).settled⟩ aft r

/-! ## The same apart from one field -/

/-- The fields of `t` other than `m`. -/
def without (m : Leaf c) (t : List (Leaf c)) : List (Leaf c) := t.filter fun l => !decide (l = m)

/-- **A field that is known in both makes no difference to an order.** -/
theorem Known.without {P P' : ID → Option Nat} {D E : DecisionMap} {m : Leaf c} (h : Known d D E m) :
    ∀ g t : List (Leaf c), At d P P' D E (g ++ t) ↔ At d P P' D E (g ++ Adaptive.without m t)
  | _, [] => Iff.rfl
  | g, l :: t => by
    by_cases hl : l = m
    · subst hl
      have e : Adaptive.without l (l :: t) = Adaptive.without l t := by
        unfold Adaptive.without
        rw [List.filter_cons, decide_eq_true rfl]
        rfl
      rw [e]
      exact Iff.trans ⟨h.take, h.put⟩ (h.without g t)
    · have e : Adaptive.without m (l :: t) = l :: Adaptive.without m t := by
        unfold Adaptive.without
        rw [List.filter_cons, decide_eq_false hl]
        rfl
      have ih := h.without (P := P) (P' := P') (g ++ [l]) t
      rwa [← List.append_cons, ← List.append_cons, ← e] at ih

/-! ## Families of orders -/

/-- The fields before the result, and those after it. -/
abbrev Order (c : Ty) : Type := List (Leaf c) × List (Leaf c)

/-- The family tells the order `o` if the field `m` is known after the result: some member is the same apart from `m`. If
`o` asks for `m`, some member asks for it too, so that both programs have the same value there. -/
def tells (F : List (Order c)) (o : Order c) (m : Leaf c) : Bool :=
  (F.any fun s => decide (s.1 = o.1) && decide (without m s.2 = without m o.2)) &&
    (!decide (m ∈ o.2) || F.any fun s => decide (s.1 = o.1) && decide (m ∈ s.2))

/-- **A family that is enough**: every set of fields and then the result; and each order of step REP29 is told whichever
field is known. -/
def enough (F : List (Order c)) : Bool :=
  ((parts (Leaf.all c)).all fun g => decide ((g, []) ∈ F)) &&
    (orders c).all fun o => (rest o.1).all (tells F o)

theorem of_any {F : List (Order c)} {g : List (Leaf c)} {p : List (Leaf c) → Prop} [∀ t, Decidable (p t)]
    (h : (F.any fun s => decide (s.1 = g) && decide (p s.2)) = true) : ∃ t, (g, t) ∈ F ∧ p t := by
  obtain ⟨⟨g', t⟩, hs, h⟩ := List.any_eq_true.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  cases of_decide_eq_true h₁
  exact ⟨t, hs, of_decide_eq_true h₂⟩

/-- **Such a family decides the orders of step REP29.** -/
theorem enough_orders {F : List (Order c)} (h : enough F = true) (hF : ∀ o ∈ F, SameOn d e e' (order o.1 o.2)) :
    ∀ o ∈ orders c, SameOn d e e' (order o.1 o.2) := by
  obtain ⟨h₀, h⟩ := Bool.and_eq_true_iff.mp h
  have base : ∀ g : List (Leaf c), SameOn d e e' (order g []) := fun g => by
    let s := (Leaf.all c).filter fun l => decide (l ∈ g)
    refine before (g := s) (fun l h => of_decide_eq_true (List.mem_filter.mp h).2)
      (fun l h => List.mem_filter.mpr ⟨l.mem_all, decide_eq_true h⟩) ?_
    exact hF (s, []) (of_decide_eq_true (List.all_eq_true.mp h₀ s (filter_parts _ _)))
  rintro ⟨g, t⟩ ho
  refine one_known (base g) (fun l _ => base _) fun {D E m} hm hT ⟨v, hv⟩ ⟨w, hw⟩ aft => ?_
  obtain ⟨k₁, k₂⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h (g, t) ho) m (mem_rest.mpr hm))
  obtain ⟨s, hs, e₁⟩ := of_any (p := fun s => Adaptive.without m s = Adaptive.without m t) k₁
  have S := aft s (hF _ hs)
  have known : m ∈ s ∨ m ∈ t → Known d D E m := fun hmst => by
    by_cases hms : m ∈ s
    · exact known_of hT hv hw hms S
    have hmt : m ∈ t := hmst.resolve_left hms
    rcases Bool.or_eq_true_iff.mp k₂ with k₂ | k₂
    · rw [show decide (m ∈ (g, t).2) = true from decide_eq_true hmt] at k₂
      cases k₂
    · obtain ⟨s', hs', hm'⟩ := of_any (p := fun s => m ∈ s) k₂
      exact known_of hT hv hw hm' (aft s' (hF _ hs'))
  by_cases hmst : m ∈ s ∨ m ∈ t
  · have K := known hmst
    exact (K.without [] t).mpr (e₁ ▸ (K.without [] s).mp S)
  · -- Neither order asks for `m`, so they are one order.
    have same : ∀ {t : List (Leaf c)}, m ∉ t → Adaptive.without m t = t := fun hn =>
      List.filter_eq_self.mpr fun l hl => by
        rw [decide_eq_false fun h : l = m => hn (h ▸ hl)]; rfl
    rw [same fun h => hmst (.inl h), same fun h => hmst (.inr h)] at e₁
    exact e₁ ▸ S

/-- **A family that is enough decides every client** that shares the result of a piece in this environment. The members
may ask for every field after the result. -/
theorem enough_client {F : List (Order c)} (h : enough F = true) (hF : ∀ o ∈ F, SameOn d e e' (order o.1 o.2)) :
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  fields_iff.mp (enough_orders h hF)

/-- Every order that asks for each field at most once, with the fields before the result as the environment has them. -/
def allOrders (c : Ty) : List (Order c) :=
  (parts (Leaf.all c)).flatMap fun g => (seqs (rest g) (rest g).length).map (g, ·)

end Cleap.Trace.Obs.FieldsEnv.Adaptive
