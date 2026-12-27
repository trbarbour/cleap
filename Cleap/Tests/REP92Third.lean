import Cleap.Bridge.REP92Own
import Cleap.Tests.REP75Gap

/-!
# Cleap.Tests.REP92Third: a third environment doesn't force an eighteenth order (step REP92)

doc/TASK-LEAN-AFTER-928.md; results in doc/reports/REPORT-REP92.md. Step REP75 forces a tester that sees trees to 17
orders, with two environments: no field shows its coin, or one does. Here the environments are all those in which each
field has a coin of its own, and shows it or not (`shown`). So a third one can show a second field, or any set of them.

* **`sixteen`**: which fields show their coins is known. Then 16 orders tell all pieces apart: for each set of fields, those
  that wait before the result, and those that show their coin after it (`split`). `sixteen_clients`: for all clients of the
  source language.
* **`third`**: a tester that asks for all fields first. There it sees which fields show their coins (`first_shows`), so
  it needs 16 more (`third_right`, `third_path`).
* **`seventeen_exact`**: so 17 is the exact number for these environments, and no third one of them forces an eighteenth order.
* `outside`, `outside_fails`: an environment whose fields share coins. There these orders aren't enough. So `seventeen_exact`
  is no bound for all environments.
-/

namespace Cleap.Tests.REP92Third

open Cleap.REP66
open KicsLean Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.Coins Cleap.Trace.Obs.Coins.OwnCoin
open Cleap.Tests.REP38Four Cleap.Tests.REP47Groups Cleap.Tests.REP58Join Cleap.Tests.REP66Adaptive
open Cleap.Tests.REP75Gap (fields Comp comps comps_only comps_mem named left right left_right same_look Seen label_facts setOf
  setOf_mem put half longer constant constant_iff)

attribute [-instance] Fin.instLinearOrderPackage

variable {c : Ty}

/-! ## Sixteen orders, if it is known which fields show their coins -/

/-- **The environments**: each field has a coin of its own, and shows it if `s` says so. -/
def shown (π : Names c) (s : Leaf c → Bool) : Leaf c → Field := field s π.label

theorem label_inj (π : Names c) (l l' : Leaf c) (h : π.label l = π.label l') : l = l' := by
  rw [← π.name_label l, h, π.name_label]

/-- The fields `X`: those that wait before the result, and those that show their coin after it. -/
def split (s : Leaf c → Bool) (X : List (Leaf c)) : Order c := (X.filter fun l => !s l, X.filter s)

/-- One order for each set of fields. -/
def orders (s : Leaf c → Bool) : List (Order c) := (parts (Leaf.all c)).map (split s)

theorem filter_nothing {α : Type} {p : α → Bool} : ∀ {xs : List α}, (∀ x ∈ xs, p x = false) → xs.filter p = []
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filter_cons, h x List.mem_cons_self, ite_eq_right nofun]
    exact filter_nothing fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem filter_one {α : Type} [DecidableEq α] {i : α} : ∀ {xs : List α}, xs.Nodup → i ∈ xs →
    (xs.filter fun x => decide (x = i)) = [i]
  | x :: xs, hn, hi => by
    obtain ⟨h, hn⟩ := List.nodup_cons.mp hn
    rw [List.filter_cons]
    by_cases e : x = i
    · rw [decide_eq_true e, ite_eq_left rfl, e, filter_nothing fun y hy => decide_eq_false fun h' => h (by
        rw [e, ← h']; exact hy)]
    · rw [decide_eq_false e, ite_eq_right nofun]
      exact filter_one hn ((List.mem_cons.mp hi).resolve_left (Ne.symm e))

/-- **Sixteen orders are enough**, if it is known which fields show their coins. -/
theorem sixteen (π : Names c) (s : Leaf c → Bool) {e e' : Piece (Leaf c)}
    (h : ∀ o ∈ orders s, obs (shown π s) e o.1 o.2 = obs (shown π s) e' o.1 o.2) (g t : List (Leaf c)) :
    obs (shown π s) e g t = obs (shown π s) e' g t := by
  have use : ∀ p : Leaf c → Bool,
      obs (shown π s) e ((Leaf.all c).filter fun l => p l && !s l) ((Leaf.all c).filter fun l => p l && s l) =
      obs (shown π s) e' ((Leaf.all c).filter fun l => p l && !s l) ((Leaf.all c).filter fun l => p l && s l) := fun p => by
    have := h _ (List.mem_map_of_mem (filter_parts p (Leaf.all c)))
    unfold split at this
    rw [List.filter_filter, List.filter_filter, List.filter_congr fun l _ => Bool.and_comm (!s l) (p l),
      List.filter_congr fun l _ => Bool.and_comm (s l) (p l)] at this
    exact this
  refine own_all (label_inj π) (fun K => (Leaf.all c).filter K) (fun K _ i => ?_) (fun K hK => ⟨?_, fun i hi => ?_⟩) g t
  · exact List.mem_filter.trans ⟨And.right, fun h => ⟨i.mem_all, h⟩⟩
  · have e₁ : ∀ l, (K l && !s l) = K l := fun l => by
      cases hk : K l with
      | false => rfl
      | true => rw [hK l hk]; rfl
    have e₂ : ∀ l, (K l && s l) = false := fun l => by
      cases hk : K l with
      | false => rfl
      | true => rw [hK l hk]; rfl
    have := use K
    rw [List.filter_congr fun l _ => e₁ l, filter_nothing fun l _ => e₂ l] at this
    exact this
  · have known : K i = false := by
      cases hk : K i with
      | false => rfl
      | true => rw [hK i hk] at hi; cases hi
    have e₁ : ∀ l, (add K i l && !s l) = K l := fun l => by
      by_cases e : l = i
      · rw [e, hi, known, Bool.not_true, Bool.and_false]
      · rw [add_ne K e]
        cases hk : K l with
        | false => rfl
        | true => rw [hK l hk]; rfl
    have e₂ : ∀ l, (add K i l && s l) = decide (l = i) := fun l => by
      by_cases e : l = i
      · rw [e, hi, add_self, decide_eq_true rfl]; rfl
      · rw [add_ne K e, decide_eq_false e]
        cases hk : K l with
        | false => rfl
        | true => rw [hK l hk]; rfl
    have := use (add K i)
    rw [List.filter_congr fun l _ => e₁ l, List.filter_congr fun l _ => e₂ l, filter_one (nodup_all c) i.mem_all] at this
    exact this

/-- **For all clients of the source language.** -/
theorem sixteen_clients (h : Four c) (π : Names c) (s : Leaf c → Bool) {e e' : Piece (Leaf c)}
    (hs : ∀ o ∈ orders s, SameOn (env (shown π s)) e.tm e'.tm (order o.1 o.2)) : Same (env (shown π s)) e.tm e'.tm :=
  (same_iff_full h).mpr fun o _ => (same_iff ..).mpr (sixteen π s (fun o ho => (same_iff ..).mp (hs o ho)) o.1 o.2)

theorem orders_length (h : Four c) (s : Leaf c → Bool) : (orders s).length = 16 := by
  unfold orders; rw [List.length_map]; exact (parts_facts h).2

/-- A part of a list is what a test on its members leaves. -/
theorem part_eq {α : Type} [DecidableEq α] : ∀ {xs g : List α}, xs.Nodup → g.Sublist xs → (xs.filter fun x => decide (x ∈ g)) = g
  | [], _, _, h => (List.sublist_nil.mp h).symm
  | x :: xs, g, hn, h => by
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    rw [List.filter_cons]
    cases h with
    | cons _ h =>
      rw [decide_eq_false fun h' => hx (h.subset h'), ite_eq_right nofun]
      exact part_eq hn h
    | @cons_cons g _ _ h =>
      rw [decide_eq_true List.mem_cons_self, ite_eq_left rfl, List.filter_congr fun y hy => ?_, part_eq hn h]
      refine decide_eq_decide.mpr (List.mem_cons.trans ⟨fun e => e.resolve_left fun e => hx (e ▸ hy), .inr⟩)

theorem orders_full (s : Leaf c → Bool) : ∀ o ∈ orders s, o ∈ full c := fun o ho => by
  obtain ⟨X, hX, rfl⟩ := List.mem_map.mp ho
  have hn : X.Nodup := (nodup_all c).sublist (sublist_of_parts hX)
  refine put ?_ (hn.sublist List.filter_sublist) fun l hl hl' => ?_
  · rw [← part_eq (nodup_all c) (sublist_of_parts hX)]
    rw [List.filter_filter]
    exact filter_parts _ _
  · have h₁ := (List.mem_filter.mp hl).2
    have h₂ := (List.mem_filter.mp hl').2
    rw [h₁] at h₂; cases h₂

/-! ## A tester that asks for all fields first -/

/-- **Right for these environments**, and all pieces. -/
structure JudgesOwn (T : Tester (Order c) (Coins.Tree (List Bool) × Coins.Tree (List Bool))) : Prop where
  asks : Asks T
  right : ∀ (π : Names c) (s : Leaf c → Bool) (e e' : Piece (Leaf c)),
    T.run (fun o => (obs (shown π s) e o.1 o.2, obs (shown π s) e' o.1 o.2)) = true ↔
      ∀ o ∈ full c, obs (shown π s) e o.1 o.2 = obs (shown π s) e' o.1 o.2

/-- **The first order shows which environment it is**: a field shows its coin if it has two values. -/
theorem first_shows (π : Names c) (s : Leaf c → Bool) (e : Piece (Leaf c)) :
    (fun l => !constant l (obs (shown π s) e (Leaf.all c) [])) = s := funext fun l => by
  have val : ∀ k, (shown π s l).val (fun _ => k) = value s l k := fun k => by cases k <;> rfl
  cases hs : s l with
  | true =>
    cases hc : constant l (obs (shown π s) e (Leaf.all c) []) with
    | false => rfl
    | true =>
      obtain ⟨v, hv⟩ := constant_iff.mp hc
      have : ∀ k, k = v := fun k => by
        have := (val k).symm.trans (hv _)
        unfold value at this
        rw [hs] at this
        exact this
      exact nomatch (this false).trans (this true).symm
  | false =>
    rw [constant_iff.mpr ⟨true, fun ρ => ?_⟩]
    · rfl
    · show (if ρ (π.label l) then value s l true else value s l false) = true
      unfold value
      rw [hs]
      cases ρ (π.label l) <;> rfl

/-- The orders after the first one. -/
def others (s : Leaf c → Bool) : List (Order c) := (orders s).filter fun o => !decide (o = (Leaf.all c, []))

/-- **The tester.** It asks for all fields and the result. Then it knows which fields show their coins, and asks the orders for
these, up to the first difference. -/
def third (c : Ty) : Tester (Order c) (Coins.Tree (List Bool) × Coins.Tree (List Bool)) :=
  .ask (Leaf.all c, []) fun r => if r.1 = r.2 then
    .inOrder (fun p => decide (p.1 = p.2)) (others fun l => !constant l r.1) else .done false

theorem all_full : (Leaf.all c, []) ∈ full c := by
  refine put ?_ .nil nofun
  have := filter_parts (fun _ : Leaf c => true) (Leaf.all c)
  rwa [List.filter_eq_self.mpr fun _ _ => rfl] at this

theorem third_right : JudgesOwn (third c) where
  asks v o ho := by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact all_full
    have ho : o ∈ Tester.path v (if (v (Leaf.all c, [])).1 = (v (Leaf.all c, [])).2 then _ else _) := ho
    by_cases hr : (v (Leaf.all c, [])).1 = (v (Leaf.all c, [])).2
    · rw [ite_eq_left hr] at ho
      exact orders_full _ o (List.mem_filter.mp ((Tester.inOrder_path _ _ _).2 o ho)).1
    · rw [ite_eq_right hr] at ho; cases ho
  right π s e e' := by
    show (if obs (shown π s) e (Leaf.all c) [] = obs (shown π s) e' (Leaf.all c) [] then _ else _ :
      Tester (Order c) _).run _ = true ↔ _
    by_cases hr : obs (shown π s) e (Leaf.all c) [] = obs (shown π s) e' (Leaf.all c) []
    · rw [ite_eq_left hr, Tester.inOrder_run, first_shows]
      constructor
      · intro hs o _
        refine sixteen π s (fun o ho => ?_) o.1 o.2
        by_cases ho' : o = (Leaf.all c, [])
        · rw [ho']; exact hr
        · exact of_decide_eq_true (hs o (List.mem_filter.mpr ⟨ho, by rw [decide_eq_false ho']; rfl⟩))
      · exact fun hs o ho => decide_eq_true (hs o (orders_full s o (List.mem_filter.mp ho).1))
    · rw [ite_eq_right hr]
      exact ⟨nofun, fun hs => (hr (hs _ all_full)).elim⟩

/-- **It asks 17 orders at most**, whatever it sees. -/
theorem third_path (h : Four c) (v : Order c → Coins.Tree (List Bool) × Coins.Tree (List Bool)) :
    ((third c).path v).length ≤ 17 := by
  show (Tester.path v (if (v (Leaf.all c, [])).1 = (v (Leaf.all c, [])).2 then _ else _)).length + 1 ≤ 17
  refine Nat.succ_le_succ ?_
  by_cases hr : (v (Leaf.all c, [])).1 = (v (Leaf.all c, [])).2
  · rw [ite_eq_left hr]
    exact Nat.le_trans (Tester.inOrder_path _ _ _).1 (orders_length h _ ▸ List.length_filter_le _ _)
  · rw [ite_eq_right hr]; exact Nat.zero_le _

/-! ## At least 17

The argument is that of step REP75 (`need_first`, `need_second`, `seventeen` there). It uses a tester only on the two
environments `named π false` and `named π true`, and both belong to the family. So it is repeated here for testers that are right
for the family, and need not be right for others. -/

/-- The two environments of step REP75 belong to the family. -/
theorem named_shown (π : Names c) (b : Bool) : named π b = shown π fun l => decide (π.label l = 0) && b := funext fun l => by
  show (if π.label l = 0 ∧ b = true then Field.see (π.label l) (.out false) (.out true) else .wait (π.label l)) = _
  have key : ∀ k : Bool, (decide (π.label l = 0) && b) = k → shown π (fun l => decide (π.label l = 0) && b) l =
      .see (π.label l) (.out (if k then false else true)) (.out (if k then true else true)) := fun k hk => by
    unfold shown OwnCoin.field value
    rw [show (fun l => decide (π.label l = 0) && b) l = k from hk]
  by_cases h : π.label l = 0 ∧ b = true
  · rw [ite_eq_left h, key true (by rw [decide_eq_true h.1, h.2]; rfl)]; rfl
  · rw [ite_eq_right h, key false (Bool.eq_false_iff.mpr fun h' => h
      ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h').1, (Bool.and_eq_true_iff.mp h').2⟩)]; rfl

theorem JudgesOwn.named {T : Tester (Order c) _} (hT : JudgesOwn T) (π : Names c) (b : Bool) (e e' : Piece (Leaf c)) :
    T.run (fun o => (obs (REP75Gap.named π b) e o.1 o.2, obs (REP75Gap.named π b) e' o.1 o.2)) = true ↔
      ∀ o ∈ full c, obs (REP75Gap.named π b) e o.1 o.2 = obs (REP75Gap.named π b) e' o.1 o.2 := by
  rw [named_shown]; exact hT.right ..

/-- **The path for two equal pieces has an order that each pair needs.** -/
theorem meets (h : Four c) {T : Tester (Order c) _} (hT : JudgesOwn T) (π : Names c) {b : Bool} {x : Comp} (hx : x ∈ comps)
    (hf : x.Fine b) (hs : ∀ o ∈ every, x.agrees b o = !x.sees o) (ho : ∃ o ∈ full c, x.sees (o.1.map π.label,
        o.2.map π.label) = true) :
    ∃ o ∈ T.path (Seen π b), x.sees (o.1.map π.label, o.2.map π.label) = true := by
  have key : ∀ o ∈ full c, obs (named π b) (left π) o.1 o.2 = obs (named π b) (right π x) o.1 o.2 ↔
      x.sees (o.1.map π.label, o.2.map π.label) = false := fun o ho => by
    rw [left_right π hx hf, hs _ ((label_facts h π).1 o ho), Bool.not_eq_true']
  obtain ⟨q, hq, hd⟩ := ho
  refine T.meets_block (w := fun o => (obs (named π b) (left π) o.1 o.2, obs (named π b) (right π x) o.1 o.2))
    (b := fun o => x.sees (o.1.map π.label, o.2.map π.label) = true) ?_ ?_
  · exact fun o ho hb => by rw [← (key o (hT.asks _ o ho)).mpr (Bool.eq_false_iff.mpr hb)]
  · intro e
    have := (key q hq).mp ((hT.named _ _ _ _).mp (e.trans ((hT.named _ _ _ _).mpr fun _ _ => rfl)) q hq)
    rw [hd] at this
    cases this

variable {T : Tester (Order c) (Coins.Tree (List Bool) × Coins.Tree (List Bool))}

/-- **In the first environment**: for each set `g` of fields and each field `a` outside of it the path has an order with `g`
before the result
and without `a`. -/
theorem need_first (h : Four c) (hT : JudgesOwn T) (π : Names c) {g : List (Leaf c)} (hg : g ∈ parts (Leaf.all c)) :
    (∃ o ∈ T.path (Seen π false), o.1 = g) ∧ ∀ a ∉ g, ∃ o ∈ T.path (Seen π false), o.1 = g ∧ a ∉ o.2 := by
  have hs : setOf π g ∈ parts [0, 1, 2, 3] := filter_parts _ _
  have hg' : alike (setOf π g) (g.map π.label) = true := alike_iff.mpr (setOf_mem π g)
  have two : ∀ a ∉ g, ∃ o ∈ T.path (Seen π false), o.1 = g ∧ a ∉ o.2 := by
    intro a ha
    have ha' : π.label a ∉ setOf π g := fun hi => by
      obtain ⟨l, hl, e⟩ := List.mem_map.mp ((setOf_mem π g _).mp hi)
      exact ha (by rw [← π.name_label a, ← e, π.name_label]; exact hl)
    have hx := ((comps_mem _ hs).1 _ ha').1
    obtain ⟨hf, hk, _⟩ := comps_only _ hx
    obtain ⟨o, ho, hsee⟩ := meets h hT π hx hf (hk nofun) ⟨(g, []), put hg .nil nofun, by
      show (alike (setOf π g) (g.map π.label) && _) = true
      rw [hg']; rfl⟩
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hsee
    refine ⟨o, ho, (label_facts h π).2 g hg _ hg' _ (mem_full (hT.asks _ o ho)).1 h₁, fun hin => ?_⟩
    have h₂ : (!decide (π.label a ∈ o.2.map π.label)) = true := h₂
    rw [decide_eq_true (List.mem_map_of_mem hin)] at h₂
    cases h₂
  refine ⟨?_, two⟩
  by_cases hall' : ∀ a ∈ Leaf.all c, a ∈ g
  · have hall : ∀ a, a ∈ g := fun a => hall' a a.mem_all
    have hx := (comps_mem _ hs).2 fun i => (setOf_mem π g i).mpr (by
      rw [← π.label_name i]; exact List.mem_map_of_mem (hall _))
    obtain ⟨hf, hk, _⟩ := comps_only _ hx
    obtain ⟨o, ho, hsee⟩ := meets h hT π hx hf (hk nofun) ⟨(g, []), put hg .nil nofun, by
      show (alike (setOf π g) (g.map π.label) && _) = true
      rw [hg']; rfl⟩
    exact ⟨o, ho, (label_facts h π).2 g hg _ hg' _ (mem_full (hT.asks _ o ho)).1 (Bool.and_eq_true_iff.mp hsee).1⟩
  · have : ∃ a ∈ Leaf.all c, a ∉ g := Decidable.byContradiction fun hn => hall' fun a _ =>
      Decidable.byContradiction fun ha => hn ⟨a, a.mem_all, ha⟩
    obtain ⟨a, _, ha⟩ := this
    obtain ⟨o, ho, e, _⟩ := two a ha
    exact ⟨o, ho, e⟩

/-- **In the second environment**: for each set `g` without the field `0` the path has two orders, one with this field after
the result and
one without. -/
theorem need_second (h : Four c) (hT : JudgesOwn T) (π : Names c) {g : List (Leaf c)} (hg : g ∈ parts (Leaf.all c))
    (ha : π.name 0 ∉ g) (k : Bool) : ∃ o ∈ T.path (Seen π true), o.1 = g ∧ decide (π.name 0 ∈ o.2) = k := by
  have hs : setOf π g ∈ parts [0, 1, 2, 3] := filter_parts _ _
  have hg' : alike (setOf π g) (g.map π.label) = true := alike_iff.mpr (setOf_mem π g)
  have back : ∀ {t : List (Leaf c)}, (0 : Fin 4) ∈ t.map π.label ↔ π.name 0 ∈ t := fun {t} =>
    ⟨fun h => by obtain ⟨l, hl, e⟩ := List.mem_map.mp h; rw [← e, π.name_label]; exact hl,
      fun h => π.label_name 0 ▸ List.mem_map_of_mem h⟩
  have ha' : (0 : Fin 4) ∉ setOf π g := fun hi => ha (back.mp ((setOf_mem π g _).mp hi))
  obtain ⟨h₀, h₁⟩ := (comps_mem _ hs).1 _ ha'
  cases k with
  | false =>
    obtain ⟨hf, hk⟩ := (comps_only _ h₀).2.2 rfl nofun
    obtain ⟨o, ho, hsee⟩ := meets h hT π h₀ hf hk ⟨(g, []), put hg .nil nofun, by
      show (alike (setOf π g) (g.map π.label) && _) = true
      rw [hg']; rfl⟩
    obtain ⟨e₁, e₂⟩ := Bool.and_eq_true_iff.mp hsee
    have e₂ : (!decide ((0 : Fin 4) ∈ o.2.map π.label)) = true := e₂
    refine ⟨o, ho, (label_facts h π).2 g hg _ hg' _ (mem_full (hT.asks _ o ho)).1 e₁, decide_eq_false fun hin => ?_⟩
    rw [decide_eq_true (back.mpr hin)] at e₂
    cases e₂
  | true =>
    obtain ⟨hf, hk⟩ := (comps_only _ (h₁ rfl)).2.2 rfl nofun
    obtain ⟨o, ho, hsee⟩ := meets h hT π (h₁ rfl) hf hk ⟨(g, [π.name 0]), put hg (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
        (fun l hl => List.mem_singleton.mp hl ▸ ha), by
      show (alike (setOf π g) (g.map π.label) && decide ((0 : Fin 4) ∈ [π.name 0].map π.label)) = true
      rw [hg', decide_eq_true (back.mpr List.mem_cons_self)]; rfl⟩
    obtain ⟨e₁, e₂⟩ := Bool.and_eq_true_iff.mp hsee
    have e₂ : decide ((0 : Fin 4) ∈ o.2.map π.label) = true := e₂
    exact ⟨o, ho, (label_facts h π).2 g hg _ hg' _ (mem_full (hT.asks _ o ho)).1 e₁,
      decide_eq_true (back.mp (of_decide_eq_true e₂))⟩

/-- **A path of 16 orders in the first environment** has nothing after the result in any of them. -/
theorem all_empty (h : Four c) (hT : JudgesOwn T) (π : Names c) (hl : (T.path (Seen π false)).length ≤ 16) :
    ∀ o ∈ T.path (Seen π false), o.2 = [] := by
  intro o ho
  obtain ⟨hp, hn⟩ := parts_facts h
  match e : o.2 with
  | [] => rfl
  | a :: t =>
    obtain ⟨hg, _, hr⟩ := mem_full (hT.asks _ o ho)
    have ha : a ∈ o.2 := e ▸ List.mem_cons_self
    obtain ⟨q, hq, e₁, e₂⟩ := (need_first h hT π hg).2 a (hr a ha)
    have := longer hp (fun g hg => (need_first h hT π hg).1) ho hq (fun e => e₂ (e ▸ ha)) e₁.symm
    rw [hn] at this
    exact absurd hl (Nat.not_le_of_lt this)

/-- **At least 17 orders** for one of the two environments and two equal pieces. -/
theorem seventeen (h : Four c) (hT : JudgesOwn T) : ∃ (π : Names c) (b : Bool), 17 ≤ (T.path (Seen π b)).length := by
  obtain ⟨π, _⟩ := names h (s := []) .nil
  by_cases hl : (T.path (Seen π false)).length ≤ 16
  case neg => exact ⟨π, false, Nat.lt_of_not_le hl⟩
  refine ⟨π, true, ?_⟩
  obtain ⟨hp, _⟩ := parts_facts h
  let a := π.name 0
  -- The path has an order with the field `0` before the result.
  have hall : Leaf.all c ∈ parts (Leaf.all c) := by
    have := filter_parts (fun _ : Leaf c => true) (Leaf.all c)
    rwa [List.filter_eq_self.mpr fun _ _ => rfl] at this
  obtain ⟨q, hq, e⟩ := (need_first h hT π hall).1
  obtain ⟨o, ho, ho', hb⟩ := T.first_common (v := Seen π false) (w := Seen π true) (b := fun o => a ∈ o.1 ∨ a ∈ o.2)
    (fun o _ hn => by
      have := same_look π (left π) (o := o) (fun h => hn (.inl h)) fun h => hn (.inr h)
      unfold Seen
      rw [this]) ⟨q, hq, .inl (e ▸ a.mem_all)⟩
  have hb : a ∈ o.1 := hb.resolve_right fun h' => by
    rw [all_empty h hT π hl o ho'] at h'; cases h'
  -- The other sixteen.
  let gs := (parts (Leaf.all c)).filter fun g => !decide (a ∈ g)
  have hgs : ∀ g ∈ gs, g ∈ parts (Leaf.all c) ∧ a ∉ g := fun g hg => by
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hg
    exact ⟨h₁, fun h => by rw [decide_eq_true h] at h₂; cases h₂⟩
  let keys : List (List (Leaf c) × Bool) := (o.1, false) :: (gs.map (·, false) ++ gs.map (·, true))
  have hk : keys.length = 17 := by
    show (gs.map (·, false) ++ gs.map (·, true)).length + 1 = 17
    rw [List.length_append, List.length_map, List.length_map, half h a]
  have hn : keys.Nodup := by
    have hg : gs.Nodup := hp.sublist List.filter_sublist
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_append.mpr ⟨?_, ?_, ?_⟩⟩
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨g, hg, e⟩ := List.mem_map.mp hm
        have e : g = o.1 := congrArg Prod.fst e
        exact (hgs g hg).2 (e ▸ hb)
      · obtain ⟨g, _, e⟩ := List.mem_map.mp hm
        cases e
    · exact List.pairwise_map.mpr (hg.imp fun h e => h (congrArg Prod.fst e))
    · exact List.pairwise_map.mpr (hg.imp fun h e => h (congrArg Prod.fst e))
    · rintro x hx y hy rfl
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, e⟩ := List.mem_map.mp hy
      cases e
  rw [← hk, ← List.length_map (as := T.path (Seen π true)) fun o : Order c => (o.1, decide (a ∈ o.2))]
  refine length_le_of_nodup hn fun x hx => ?_
  have other : ∀ (k : Bool), x ∈ gs.map (·, k) → x ∈ (T.path (Seen π true)).map fun o : Order c => (o.1, decide (a ∈ o.2)) := by
    intro k hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, e₁, e₂⟩ := need_second h hT π (hgs g hg).1 (hgs g hg).2 k
    exact List.mem_map.mpr ⟨q, hq, by rw [e₁, e₂]⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · refine List.mem_map.mpr ⟨o, ho, ?_⟩
    rw [all_empty h hT π hl o ho']
    rfl
  · rcases List.mem_append.mp hx with hx | hx
    · exact other _ hx
    · exact other _ hx

/-- **For these environments 17 is the exact number.** One tester asks 17 orders at most. Each tester that is right for them asks
17 for some environment and two equal pieces. So no third environment of the family forces an eighteenth order. -/
theorem seventeen_exact (h : Four c) : (JudgesOwn (third c) ∧ ∀ v, ((third c).path v).length ≤ 17) ∧
    ∀ T : Tester (Order c) _, JudgesOwn T → ∃ (π : Names c) (s : Leaf c → Bool) (e : Piece (Leaf c)),
      17 ≤ (T.path fun o => (obs (shown π s) e o.1 o.2, obs (shown π s) e o.1 o.2)).length := by
  refine ⟨⟨third_right, third_path h⟩, fun T hT => ?_⟩
  obtain ⟨π, b, hb⟩ := seventeen h hT
  refine ⟨π, fun l => decide (π.label l = 0) && b, left π, ?_⟩
  unfold Seen at hb
  rw [named_shown] at hb
  exact hb

/-! ## Outside of the family -/

/-- The first two fields share the coins `0` and `2`, and the others are fixed. The field `0` looks at the coin `2` only after
some values of the coin `0`, and the field `1` the other way round. -/
def outside : Fin 4 → Field
  | 0 => .see 0 (.out true) (.see 2 (.out true) (.out false))
  | 1 => .see 2 (.out false) (.see 0 (.out false) (.out true))
  | _ => .out false

/-- Two pieces that ask for one of these fields, toss, and ask for the other one. -/
def firstPiece : Piece (Fin 4) := .ask 1 (.toss (.ask 0 (.out false)) (.ask 0 (.out true)))
def secondPiece : Piece (Fin 4) := .ask 0 (.toss (.ask 1 (.out false)) (.ask 1 (.out true)))

/-- The fields with two values. -/
def two (i : Fin 4) : Bool := decide (i = 0) || decide (i = 1)

/-- **There the orders of `sixteen` aren't enough.** The first two fields have two values and the others one, so these are the
orders that the tester asks. The pieces agree in all of them, and in the first one, but not if one of the two fields is asked for
before the result and the other one isn't. -/
theorem outside_fails : (∀ i, two i = false → outside i = .out false) ∧
    (∀ i, two i = true → (outside i).val (fun _ => false) ≠ (outside i).val fun _ => true) ∧
    (∀ X ∈ parts [0, 1, 2, 3], obs outside firstPiece (X.filter fun i => !two i) (X.filter two) =
      obs outside secondPiece (X.filter fun i => !two i) (X.filter two)) ∧
    obs outside firstPiece [0, 1, 2, 3] [] = obs outside secondPiece [0, 1, 2, 3] [] ∧
    obs outside firstPiece [0] [] ≠ obs outside secondPiece [0] [] := by decide +kernel

end Cleap.Tests.REP92Third

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.add_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.add_self
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.add_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.add_ne
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.add_known' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.add_known
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.add_comm' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.add_comm
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.form_known' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.form_known
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.form_shown' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.form_shown
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.form_wait' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.form_wait
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.ask_cases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.ask_cases
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.Fresh.less' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.Fresh.less
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.form_fresh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.form_fresh
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.set_own' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.set_own
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.set_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.set_ne
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.Near.set' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.Near.set
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.Near.wait' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.Near.wait
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.Knows.set' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.Knows.set
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.field_known' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.field_known
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.field_new' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.field_new
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.read_form' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.read_form
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.read_last' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.read_last
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.read_lasts' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.read_lasts
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.reads_seen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.reads_seen
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.report_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.report_near
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.later_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.later_form
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.reads_knows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.reads_knows
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.obs_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.obs_later
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.obs_of_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.obs_of_form
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.last_known' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.last_known
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.last_shown' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.last_shown
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.full
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.comp_coin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.comp_coin
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.last_wait' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.last_wait
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.form_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.form_last
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.form_lasts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.form_lasts
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.form_drop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.form_drop
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.stays' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.stays
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.one_only' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.one_only
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.then_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.then_ne
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.then_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.then_self
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.shows_both' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.shows_both
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.no_root' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.no_root
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.form_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.form_inj
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.form_of_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.form_of_later
/-- info: 'Cleap.Trace.Obs.Coins.OwnCoin.own_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.OwnCoin.own_all
/-- info: 'Cleap.Tests.REP92Third.label_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.label_inj
/-- info: 'Cleap.Tests.REP92Third.filter_nothing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.filter_nothing
/-- info: 'Cleap.Tests.REP92Third.filter_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.filter_one
/-- info: 'Cleap.Tests.REP92Third.sixteen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.sixteen
/-- info: 'Cleap.Tests.REP92Third.sixteen_clients' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.sixteen_clients
/-- info: 'Cleap.Tests.REP92Third.orders_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.orders_length
/-- info: 'Cleap.Tests.REP92Third.part_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.part_eq
/-- info: 'Cleap.Tests.REP92Third.orders_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.orders_full
/-- info: 'Cleap.Tests.REP92Third.first_shows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.first_shows
/-- info: 'Cleap.Tests.REP92Third.all_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.all_full
/-- info: 'Cleap.Tests.REP92Third.third_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.third_right
/-- info: 'Cleap.Tests.REP92Third.third_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.third_path
/-- info: 'Cleap.Tests.REP92Third.named_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.named_shown
/-- info: 'Cleap.Tests.REP92Third.JudgesOwn.named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.JudgesOwn.named
/-- info: 'Cleap.Tests.REP92Third.meets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.meets
/-- info: 'Cleap.Tests.REP92Third.need_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.need_first
/-- info: 'Cleap.Tests.REP92Third.need_second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.need_second
/-- info: 'Cleap.Tests.REP92Third.all_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.all_empty
/-- info: 'Cleap.Tests.REP92Third.seventeen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.seventeen
/-- info: 'Cleap.Tests.REP92Third.seventeen_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.seventeen_exact
/-- info: 'Cleap.Tests.REP92Third.outside_fails' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP92Third.outside_fails
