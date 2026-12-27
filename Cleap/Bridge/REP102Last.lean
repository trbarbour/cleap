import Cleap.Bridge.REP102Mean

/-!
# Cleap.Bridge.REP102Last: one of two last orders can always go, for pieces (step REP102)

doc/TASK-LEAN-AFTER-976.md, "REP102"; doc/DESIGN.md D24, Q22. `Cleap/Bridge/REP102Mean.lean` compares forms in one state. Here are
the pieces and all states that can come up.

* `Others F g a b e e'`: the two pieces agree if the client asks for both fields after the result, or for none of the two. The
  fields `g` come first.
* `closed_last`: a field with one value in each state needs no last order.
* **`one_goes`**: for the one field or for the other, agreement in `Others` and in the other field's last order is enough.
-/

namespace Cleap.Trace.Obs.Coins.LastOne

open LastTwo
open Tree (leaf node All)

section Pieces

variable {α : Type} {F : α → Field}

/-- What has one value keeps it when more is known. -/
theorem read_value {v : Bool} : ∀ (f : Field) {S S' : St}, LastTwo.Ext S S' → ((f.read S).All fun x => x.1 = v) →
    (f.read S').All fun x => x.1 = v
  | .out _, _, _, _, h => h
  | .see j f₀ f₁, S, S', hS, h => by
    unfold Field.read at h ⊢
    cases hj : S j with
    | some k =>
      rw [hj] at h
      rw [hS j k hj]
      cases k with
      | false => exact read_value f₀ hS h
      | true => exact read_value f₁ hS h
    | none =>
      rw [hj] at h
      have up : ∀ k, S' j = some k → LastTwo.Ext (S.set j k) S' := fun k hk i b hi => by
        unfold St.set at hi
        by_cases e : i = j
        · rw [ite_eq_left e] at hi; rw [e, hk, hi]
        · rw [ite_eq_right e] at hi; exact hS i b hi
      have both : ∀ k, S' j = none → LastTwo.Ext (S.set j k) (S'.set j k) := fun k _ i b hi => by
        unfold St.set at hi ⊢
        by_cases e : i = j
        · rw [ite_eq_left e] at hi ⊢; exact hi
        · rw [ite_eq_right e] at hi ⊢; exact hS i b hi
      cases hj' : S' j with
      | none => exact ⟨read_value f₀ (both false hj') h.1, read_value f₁ (both true hj') h.2⟩
      | some k => cases k with
        | false => exact read_value f₀ (up false hj') h.1
        | true => exact read_value f₁ (up true hj') h.2

/-- A field that still shows both values after some reading of another one shows them before it. -/
theorem open_before {a b : α} {S : St} (h : OpenA (F a).read (F b).read S) : ¬ Const Prod.fst ((F a).read S) := fun ⟨_, hv⟩ =>
  (h.both (read_ext (F b) S)).elim fun _ hx => hx.1 ⟨_, read_value _ hx.2 hv⟩

variable [DecidableEq α]

/-- What a piece does if all fields but `i` are known. -/
def way (i : α) : Piece α → Way
  | .out r => leaf (.inl r)
  | .ask j e => if j = i then leaf (.inr (all e)) else way i e
  | .toss e₀ e₁ => node (way i e₀) (way i e₁)

theorem way_known (i : α) : ∀ e : Piece α, (way i e).bind known_ = all e
  | .out _ => rfl
  | .ask j e => by
    show (if j = i then leaf (.inr (all e)) else way i e).bind known_ = all e
    by_cases h : j = i
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]; exact way_known i e
  | .toss e₀ e₁ => by
    show node _ _ = node _ _
    rw [way_known i e₀, way_known i e₁]

theorem later_none {S : St} {i : α} (hS : ∀ j, j ≠ i → Known F S j) : ∀ e : Piece α,
    later F e [] S = (way i e).bind (none_ ((F i).read S))
  | .out _ => rfl
  | .ask j e => by
    show _ = (if j = i then leaf (.inr (all e)) else way i e).bind _
    by_cases h : j = i
    · rw [ite_eq_left h, h, later_ask]
      exact bind_congr ((known_all hS).imp fun x hx => later_all hx.1 rfl e)
    · rw [ite_eq_right h, later_skip (hS j h), later_none hS e]
  | .toss e₀ e₁ => by
    show node (later F e₀ [] S) (later F e₁ [] S) = node _ _
    rw [later_none hS e₀, later_none hS e₁]

theorem later_closed {S : St} {i : α} {v : Bool} (hS : ∀ j, j ≠ i → Known F S j) (hv : ((F i).read S).All fun x => x.1 = v) :
    ∀ e : Piece α, later F e [i] S = (way i e).bind (last_ v ((F i).read S))
  | .out r => by
    show (reads F [i] S).bind _ = ((F i).read S).bind _
    rw [reads_one, bind_bind]
    exact bind_congr (hv.imp fun x hx => by show leaf [r, x.1] = _; rw [hx])
  | .ask j e => by
    show _ = (if j = i then leaf (.inr (all e)) else way i e).bind _
    by_cases h : j = i
    · rw [ite_eq_left h, h, later_ask]
      refine bind_congr (((known_all hS).and hv).imp fun x hx => ?_)
      rw [later_all (vs := [v]) hx.1.1 (by rw [reads_one, hx.1.2, ← hx.2]; rfl) e]
    · rw [ite_eq_right h, later_skip (hS j h), later_closed hS hv e]
  | .toss e₀ e₁ => by
    show node (later F e₀ [i] S) (later F e₁ [i] S) = node _ _
    rw [later_closed hS hv e₀, later_closed hS hv e₁]

variable {e e' : Piece α} {g : List α} {i a b : α}

/-- **A field with one value in each state needs no last order.** Two orders that ask for nothing after the result do. -/
theorem closed_last (hg : ∀ j, j ≠ i → j ∈ g) (hc : (reads F g St.none).All fun x => Const Prod.fst ((F i).read x.2))
    (h : obs F e g [] = obs F e' g []) (h' : obs F e (g ++ [i]) [] = obs F e' (g ++ [i]) []) :
    obs F e g [i] = obs F e' g [i] := by
  have h' := (all_reads_append (p := fun S => later F e [] S = later F e' [] S) i g St.none).mp (obs_eq_iff.mp h')
  refine obs_eq_iff.mpr ((((reads_known g St.none).and hc).and ((obs_eq_iff.mp h).and h')).imp fun x hx => ?_)
  obtain ⟨⟨hk, v, hv⟩, h₀, h₁⟩ := hx
  have hS : ∀ j, j ≠ i → Known F x.2 j := fun j hj => hk.2 j (hg j hj)
  have ha : all e = all e' := any ((h₁.and (known_all hS)).imp fun y hy => by
    have hy' := hy.1
    rw [later_all (vs := []) hy.2.1 rfl, later_all (vs := []) hy.2.1 rfl] at hy'
    exact results_inj (fun _ _ h => (List.cons.inj h).1) hy')
  rw [later_closed hS hv, later_closed hS hv]
  rw [later_none hS, later_none hS] at h₀
  exact closed_goes v h₀ (by rw [way_known, way_known, ha])

/-- The two pieces agree if the client asks for both fields after the result, and if it asks for nothing after it. -/
structure Others (F : α → Field) (g : List α) (a b : α) (e e' : Piece α) : Prop where
  both : obs F e g [a, b] = obs F e' g [a, b]
  first : obs F e (g ++ [a]) [] = obs F e' (g ++ [a]) []
  second : obs F e (g ++ [b]) [] = obs F e' (g ++ [b]) []
  all : obs F e ((g ++ [a]) ++ [b]) [] = obs F e' ((g ++ [a]) ++ [b]) []
  all' : obs F e ((g ++ [b]) ++ [a]) [] = obs F e' ((g ++ [b]) ++ [a]) []

omit [DecidableEq α] in
theorem some_or_all {β : Type} (p : β → Prop) [DecidablePred p] (t : Tree β) : Some p t ∨ t.All fun y => ¬ p y :=
  if h : Some p t then .inl h else .inr (not_some h)

omit [DecidableEq α] in
theorem before_append {p : St → Prop} : ((reads F (g ++ [b]) St.none).All fun x => p x.2) ↔
    (reads F g St.none).All fun x => ((F b).read x.2).All fun y => p y.2 := all_reads_append b g St.none

/-- The forms agree if the last order does, and the field is open in some state. -/
theorem one_of_last (hg : ∀ j, j ≠ i → j ∈ g) (ho : Some (fun x => ¬ Const Prod.fst ((F i).read x.2)) (reads F g St.none))
    (h : obs F e g [i] = obs F e' g [i]) : one i e = one i e' :=
  (ho.both ((reads_known g St.none).and (obs_eq_iff.mp h))).elim fun x hx => by
    have hS : ∀ j, j ≠ i → Known F x.2 j := fun j hj => hx.2.1.2 j (hg j hj)
    have h := hx.2.2
    rw [later_last hS, later_last hS] at h
    exact show₁_inj (p := fun l => l[1]?.getD false) (q := Prod.fst) hx.1 (fun _ _ => rfl) (fun _ _ _ e => (List.cons.inj e).1) h

omit [DecidableEq α] in
theorem some_append {p : St → Prop} (h : Some (fun x => Some (fun y => p y.2) ((F b).read x.2)) (reads F g St.none)) :
    Some (fun x => p x.2) (reads F (g ++ [b]) St.none) := by
  have key : ∀ (g : List α) (S : St), Some (fun x => Some (fun y => p y.2) ((F b).read x.2)) (reads F g S) →
      Some (fun x => p x.2) (reads F (g ++ [b]) S) := by
    have bind_ : ∀ {β γ : Type} {q : γ → Prop} {f : β → Tree γ} {t : Tree β}, Some q (t.bind f) ↔
        Some (fun x => Some q (f x)) t := by
      intro β γ q f t
      induction t with
      | leaf _ => exact Iff.rfl
      | node _ _ h₀ h₁ => exact or_congr h₀ h₁
    intro g
    induction g with
    | nil => exact fun S h => bind_.mpr h
    | cons i g ih =>
      intro S h
      refine bind_.mpr ((bind_.mp h).imp_ fun x hx => ?_)
      exact (bind_ (q := fun x : List Bool × St => p x.2) (f := fun y : List Bool × St => leaf (x.1 :: y.1, y.2))).mpr
        (ih x.2 ((bind_ (f := fun y : List Bool × St => leaf (x.1 :: y.1, y.2))).mp hx))
  exact key g St.none h

/-- **One of the two last orders can go**, whatever the environment does. Which one it is depends on the environment only. -/
theorem one_goes (F : α → Field) {g : List α} {a b : α} (hab : a ≠ b) (hg : ∀ i, i ≠ a → i ≠ b → i ∈ g) :
    (∀ e e' : Piece α, Others F g a b e e' → obs F e (g ++ [a]) [b] = obs F e' (g ++ [a]) [b] →
        obs F e (g ++ [b]) [a] = obs F e' (g ++ [b]) [a]) ∨
      ∀ e e' : Piece α, Others F g a b e e' → obs F e (g ++ [b]) [a] = obs F e' (g ++ [b]) [a] →
        obs F e (g ++ [a]) [b] = obs F e' (g ++ [a]) [b] := by
  have hga : ∀ j, j ≠ a → j ∈ g ++ [b] := fun j hj => List.mem_append.mpr
    (if h : j = b then .inr (List.mem_singleton.mpr h) else .inl (hg j hj h))
  have hgb : ∀ j, j ≠ b → j ∈ g ++ [a] := fun j hj => List.mem_append.mpr
    (if h : j = a then .inr (List.mem_singleton.mpr h) else .inl (hg j h hj))
  rcases some_or_all (fun x : List Bool × St => OpenA (F a).read (F b).read x.2) (reads F g St.none) with ha | ha
  case inr =>
    refine .inl fun e e' h _ => closed_last hga ?_ h.second h.all'
    exact before_append (p := fun S => Const Prod.fst ((F a).read S)) |>.mpr (ha.imp fun x hx => (not_some hx).imp
        fun y hy => Decidable.not_not.mp hy)
  rcases some_or_all (fun x : List Bool × St => OpenB (F a).read (F b).read x.2) (reads F g St.none) with hb | hb
  case inr =>
    refine .inr fun e e' h _ => closed_last hgb ?_ h.first h.all
    exact before_append (p := fun S => Const Prod.fst ((F b).read S)) |>.mpr (hb.imp fun x hx => (not_some hx).imp
        fun y hy => Decidable.not_not.mp hy)
  obtain ⟨x, hx, hxs⟩ : ∃ x : List Bool × St, OpenA (F a).read (F b).read x.2 ∧ ∀ q : List Bool × St → Prop,
      (reads F g St.none).All q → q x := pick ha
  obtain ⟨z, hz, hzs⟩ : ∃ x : List Bool × St, OpenB (F a).read (F b).read x.2 ∧ ∀ q : List Bool × St → Prop,
      (reads F g St.none).All q → q x := pick hb
  have rest : ∀ {y : List Bool × St}, (∀ q : List Bool × St → Prop, (reads F g St.none).All q → q y) → Rest F a b y.2 :=
    fun hy i ha hb => (hy _ (reads_known g St.none)).2 i (hg i ha hb)
  have joint : ∀ {e e' : Piece α} {y : List Bool × St}, (∀ q : List Bool × St → Prop, (reads F g St.none).All q → q y) →
      Others F g a b e e' → (two a b e).bind (view (F a).read (F b).read y.2) = (two a b e').bind (view (F a).read
          (F b).read y.2) :=
    fun hy h => by
      have h := hy _ (obs_eq_iff.mp h.both)
      rw [later_two hab (rest hy), later_two hab (rest hy)] at h
      exact h
  have ha₁ := open_before hx
  have hb₁ := open_before hz
  rcases compare (fun t => decide (¬ Const Prod.fst t)) (fun t => decide (¬ Const atA t)) ((F a).read x.2)
      (view (F a).read (F b).read x.2 (false, leaf (leaf false))) with hd | hd
  · refine .inl fun e e' h hl => last_of_one ?_ hga
    have hl : one b e = one b e' := one_of_last hgb (some_append (p := fun S => ¬ Const Prod.fst ((F b).read S)) hb) hl
    rw [one_second hab, one_second hab] at hl
    rw [one_first (b := b), one_first (b := b)]
    exact first_goes ha₁ hx hd (joint hxs h) hl
  · refine .inr fun e e' h hl => last_of_one ?_ hgb
    have hl : one a e = one a e' := one_of_last hga (some_append (p := fun S => ¬ Const Prod.fst ((F a).read S)) ha) hl
    rw [one_first (b := b), one_first (b := b)] at hl
    rw [one_second hab, one_second hab]
    exact second_goes ha₁ hx hd hb₁ hz (joint hxs h) (joint hzs h) hl

end Pieces

end Cleap.Trace.Obs.Coins.LastOne
