import Cleap.Bridge.REP54Chain

/-!
# Cleap.Bridge.REP54Need: which families of orders decide, for any number of shared fields (step REP54)

doc/TASK-LEAN-AFTER-754.md; doc/DESIGN.md D24, D33, Q22. An order asks for some fields, the result, and more fields, the
tail. Step REP46 has a condition, `Meets`, that makes a family of orders decide every client, and left open whether a
family may decide without it. It may not:

* **`decides_iff`**: a family decides every client exactly if it meets the condition. This is for bits in any nesting
  and of any number, and the orders may ask for every field.
* **`least`**: so the bound of step REP46 holds for all families that decide.

There are three kinds of witnesses. `split` (`REP54Chain.lean`) makes a tail necessary, up to one field. `bare` does so
for the empty tail, and `last` for the only field that is left, whose value has to be seen.
-/

namespace Cleap.Trace.Obs.Coins.Any.Chain

open KicsLean
open FieldsEnv

variable {c : Ty}

/-! ## Two small environments, behind other fields -/

section Small

variable {α : Type} [DecidableEq α] {g : List α}

/-- Each field of `g` has a coin of its own, and the others are `f`. -/
def behind (g : List α) (f : Field (g.length + 1)) (a : α) : Field (g.length + 1) :=
  if a ∈ g then .wait (coin (g.idxOf a + 1)) else f

theorem behind_in {f : Field (g.length + 1)} {a : α} (h : a ∈ g) : behind g f a = .wait (coin (g.idxOf a + 1)) := by
  unfold behind; exact ite_eq_left h
theorem behind_out {f : Field (g.length + 1)} {a : α} (h : a ∉ g) : behind g f a = f := by
  unfold behind; exact ite_eq_right h

theorem behind_own {f : Field (g.length + 1)} (hf : ∀ v, v ≠ coin 0 → f.Avoids v) : ∀ i ∈ g,
    Own (behind g f) i (coin (g.idxOf i + 1)) := fun i hi => by
  have lt : ∀ {a}, a ∈ g → g.idxOf a + 1 < g.length + 1 := fun h => Nat.succ_lt_succ (List.idxOf_lt_length_of_mem h)
  refine ⟨behind_in hi, fun j hj => ?_⟩
  by_cases h : j ∈ g
  · rw [behind_in h]
    refine ⟨fun e => hj ?_, trivial, trivial⟩
    have e : g.idxOf j = g.idxOf i := Nat.succ.inj (coin_inj (lt h) (lt hi) e)
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem h), ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)]
    exact getElem_congr rfl e _
  · rw [behind_out h]
    exact hf _ fun e => absurd (coin_inj (lt hi) (Nat.succ_pos _) e) (Nat.succ_ne_zero _)

/-- After the fields `g` and no others the coin 0 isn't known. -/
theorem behind_clean {f : Field (g.length + 1)} {g' : List α} (h : ∀ i ∈ g', i ∈ g) :
    (reads (behind g f) g' St.none).All fun x => x.2 (coin 0) = none := by
  refine (reads_keeps (P := fun v => v ≠ coin 0) St.none fun a ha => ?_).imp fun x hx => hx _ fun h => h rfl
  rw [behind_in (h a ha)]
  exact ⟨fun e => absurd (coin_inj (Nat.succ_lt_succ (List.idxOf_lt_length_of_mem (h a ha))) (Nat.succ_pos _) e)
    (Nat.succ_ne_zero _), trivial, trivial⟩

omit [DecidableEq α] in
/-- Two pieces compared at each state before the result. -/
theorem obs_iff {N : Nat} {F : α → Field N} {e e' : Piece α} {g t : List α} : obs F e g t = obs F e' g t ↔
    (reads F g St.none).All fun x => later F e t x.2 = later F e' t x.2 := by
  unfold obs
  rw [Tree.bind_eq_iff]
  exact Tree.All.congr (all fun _ => cancel _)
where
  all {β : Type} {p : β → Prop} (h : ∀ y, p y) : ∀ {t : Tree β}, t.All p
    | .leaf _ => h _
    | .node _ _ => ⟨all h, all h⟩

/-- A field outside `g` before the result makes the coin 0 known. -/
theorem behind_known {f : Field (g.length + 1)} (hf : ∀ S, (f.read S).All fun x => x.2 (coin 0) ≠ none) {g' : List α}
    {a : α} (ha : a ∈ g') (hag : a ∉ g) : (reads (behind g f) g' St.none).All fun x => x.2 (coin 0) ≠ none :=
  reads_known (a := a) (fun S => by rw [behind_out hag]; exact hf S) _ (.inl ha)

/-- The orders with these fields before the result, whatever their order. -/
abbrev Same_ (g' g : List α) : Prop := ∀ a, a ∈ g' ↔ a ∈ g

/-- The hidden pieces, compared behind `g` alone and behind more fields. -/
theorem behind_iff {f : Field (g.length + 1)} (hf : ∀ v, v ≠ coin 0 → f.Avoids v)
    (hk : ∀ S, (f.read S).All fun x => x.2 (coin 0) ≠ none) {p : Piece α × Piece α} {g' t : List α} {q : Prop}
    (more : (∀ i ∈ g, i ∈ g') → (∃ a ∈ g', a ∉ g) → ∀ S, S (coin 0) ≠ none →
      later (behind g f) p.1 t S = later (behind g f) p.2 t S)
    (here : Same_ g' g → ∀ S, S (coin 0) = none → (later (behind g f) p.1 t S = later (behind g f) p.2 t S ↔ ¬ q)) :
    obs (behind g f) (hidden g p).1 g' t = obs (behind g f) (hidden g p).2 g' t ↔ ¬ (Same_ g' g ∧ q) := by
  refine (hidden_iff p g' t g (behind_own hf)).trans ?_
  rw [show (obs (behind g f) p.1 g' t = obs (behind g f) p.2 g' t) = _ from propext obs_iff]
  by_cases hsub : ∀ i ∈ g, i ∈ g'
  case neg => exact iff_of_true (fun h => (hsub h).elim) fun h => hsub fun i hi => (h.1 i).mpr hi
  by_cases hsup : ∃ i ∈ g', i ∉ g
  · obtain ⟨a, ha, hag⟩ := hsup
    exact iff_of_true (fun _ => (behind_known hk ha hag).imp fun x hx => more hsub ⟨a, ha, hag⟩ _ hx)
      fun h => hag ((h.1 a).mp ha)
  have hsup : ∀ i ∈ g', i ∈ g := fun i hi => Decidable.byContradiction fun h => hsup ⟨i, hi, h⟩
  have same : Same_ g' g := fun a => ⟨hsup a, hsub a⟩
  have clean := behind_clean (f := f) hsup
  constructor
  · intro h ⟨_, hq⟩
    exact all_false (h hsub) (clean.imp fun x hx h => (here same _ hx).mp h hq)
  · exact fun h _ => clean.imp fun x hx => (here same _ hx).mpr fun hq => h ⟨same, hq⟩

/-- **The empty tail**: the piece makes the one choice that is left, or doesn't. Any field after the result
makes it too. -/
theorem bare {a : α} (hag : a ∉ g) {g' t : List α} (hd : ∀ b ∈ t, b ∉ g') :
    let p : Piece α × Piece α := (.ask a (.out false), .out false)
    obs (behind g (.wait (coin 0))) (hidden g p).1 g' t = obs (behind g (.wait (coin 0))) (hidden g p).2 g' t ↔
      ¬ (Same_ g' g ∧ t = []) := by
  have out : ∀ {b}, b ∉ g → behind g (.wait (coin 0)) b = .wait (coin 0) := behind_out
  have still : ∀ {b}, b ∉ g → ∀ {S : St (g.length + 1)}, S (coin 0) ≠ none →
      (behind g (.wait (coin 0)) b).read S = .leaf (true, S) := fun hb S hS => by
    rw [out hb]; exact waits_known (f := .out true) (vs := [coin 0]) fun v hv => List.mem_singleton.mp hv ▸ hS
  have opens : ∀ {b}, b ∉ g → ∀ {S : St (g.length + 1)}, S (coin 0) = none → (behind g (.wait (coin 0)) b).read S =
      .node (.leaf (true, S.set (coin 0) false)) (.leaf (true, S.set (coin 0) true)) := fun hb S hS => by
    rw [out hb]; exact read_none hS
  refine behind_iff (f := .wait (coin 0)) (fun v hv => ⟨hv.symm, trivial, trivial⟩)
    (fun S => (waits_all (f := .out true) (vs := [coin 0]) S).imp fun _ h => h _ List.mem_cons_self)
    (fun _ _ S hS => ?_) fun hs S hS => ?_
  · show (((behind g (.wait (coin 0)) a).read S).bind _).bind _ = _
    rw [still hag hS]
    rfl
  · have ask : later (behind g (.wait (coin 0))) (.ask a (.out false)) t S =
        .node (later (behind g (.wait (coin 0))) (.out false) t (S.set (coin 0) false))
          (later (behind g (.wait (coin 0))) (.out false) t (S.set (coin 0) true)) := by
      show (((behind g (.wait (coin 0)) a).read S).bind _).bind _ = _
      rw [opens hag hS]
      rfl
    show later _ (.ask a _) t S = later _ (.out false) t S ↔ _
    rw [ask]
    cases t with
    | nil => exact ⟨nofun, fun h => (h rfl).elim⟩
    | cons b t =>
      refine iff_of_true ?_ nofun
      have hb : b ∉ g := fun h => hd b List.mem_cons_self ((hs b).mpr h)
      have go : ∀ S, later (behind g (.wait (coin 0))) (.out false) (b :: t) S =
          ((behind g (.wait (coin 0)) b).read S).bind fun x => (show_ (behind g (.wait (coin 0))) t x.2).bind
            fun y => .leaf ([false, x.1] ++ y) := fun S => by
        show ((reads _ (b :: t) S).bind fun y => .leaf (false :: y.1)) = _
        show (((behind g (.wait (coin 0)) b).read S).bind _).bind _ = _
        rw [show_cons.assoc]
        refine congrArg _ (funext fun x => ?_)
        unfold show_
        rw [show_cons.assoc, show_cons.assoc]
        rfl
      rw [go, go, go, opens hb hS, still hb (by rw [set_eq]; nofun), still hb (by rw [set_eq]; nofun)]
      rfl

/-- **All fields before the result**: only the result is left. -/
theorem full (hg : ∀ a, a ∈ g) {g' t : List α} (hd : ∀ b ∈ t, b ∉ g') :
    let p : Piece α × Piece α := (.out false, .out true)
    obs (behind g (.wait (coin 0))) (hidden g p).1 g' t = obs (behind g (.wait (coin 0))) (hidden g p).2 g' t ↔
      ¬ (Same_ g' g ∧ True) :=
  behind_iff (f := .wait (coin 0)) (fun _ hv => ⟨hv.symm, trivial, trivial⟩)
    (fun S => (waits_all (f := .out true) (vs := [coin 0]) S).imp fun _ h => h _ List.mem_cons_self)
    (fun _ ⟨a, _, h⟩ => (h (hg a)).elim) fun hs S _ => by
      cases t with
      | nil => exact ⟨nofun, fun h => (h trivial).elim⟩
      | cons b t => exact (hd b List.mem_cons_self ((hs b).mpr (hg b))).elim

/-- **The only field that is left** shows the coin that the piece has tossed. -/
theorem last {m : α} (hm : m ∉ g) (only : ∀ a, a ∉ g → a = m) {g' t : List α} (ht : t.Nodup) (hd : ∀ b ∈ t, b ∉ g') :
    let f : Field (g.length + 1) := .see (coin 0) (.out false) (.out true)
    obs (behind g f) (hidden g (swap m)).1 g' t = obs (behind g f) (hidden g (swap m)).2 g' t ↔
      ¬ (Same_ g' g ∧ t = [m]) := by
  intro f
  have hf : behind g f m = f := behind_out hm
  have r₀ : ∀ (S : St (g.length + 1)), f.read (S.set (coin 0) false) = .leaf (false, S.set (coin 0) false) :=
    fun S => read_false (set_eq ..)
  have r₁ : ∀ (S : St (g.length + 1)), f.read (S.set (coin 0) true) = .leaf (true, S.set (coin 0) true) :=
    fun S => read_true (set_eq ..)
  have alone : ∀ b ∈ t, (∀ i ∈ g, i ∈ g') → b = m := fun b hb h => only b fun hg => hd b hb (h b hg)
  refine behind_iff (f := f) (fun _ hv => ⟨hv.symm, trivial, trivial⟩) (fun S => ?_)
    (fun hsub ⟨a, ha, hag⟩ S hS => ?_) fun hs S hS => ?_
  · cases hS : S (coin 0) with
    | none =>
      rw [read_none hS]
      have : ∀ k, S.set (coin 0) k (coin 0) ≠ none := fun k => by rw [set_eq]; nofun
      exact ⟨this false, this true⟩
    | some k => cases k with
      | false => rw [read_false hS]; exact fun h : S _ = none => nomatch hS.symm.trans h
      | true => rw [read_true hS]; exact fun h : S _ = none => nomatch hS.symm.trans h
  · -- Nothing is left to ask for.
    have e : t = [] := by
      cases t with
      | nil => rfl
      | cons b t =>
        exact (hd b List.mem_cons_self (alone b List.mem_cons_self hsub ▸ only a hag ▸ ha)).elim
    subst e
    obtain ⟨k, hk⟩ : ∃ k, (behind g f m).read S = .leaf (k, S) := by
      rw [hf]
      cases h : S (coin 0) with
      | none => exact (hS h).elim
      | some k => cases k with
        | false => exact ⟨_, read_false h⟩
        | true => exact ⟨_, read_true h⟩
    show (((behind g f m).read S).bind _).bind _ =
      Tree.node ((((behind g f m).read S).bind _).bind _) ((((behind g f m).read S).bind _).bind _)
    rw [hk]
    rfl
  · have r : (behind g f m).read S =
        .node (.leaf (false, S.set (coin 0) false)) (.leaf (true, S.set (coin 0) true)) := by
      rw [hf]; exact read_none hS
    have e : t = [] ∨ t = [m] := by
      cases t with
      | nil => exact .inl rfl
      | cons b t =>
        cases alone b List.mem_cons_self fun i => (hs i).mpr
        cases t with
        | nil => exact .inr rfl
        | cons b' t =>
          have := alone b' (List.mem_cons_of_mem _ List.mem_cons_self) fun i => (hs i).mpr
          exact ((List.nodup_cons.mp ht).1 (this ▸ List.mem_cons_self)).elim
    show ((((behind g f m).read S).bind _).bind _ =
      Tree.node ((((behind g f m).read S).bind _).bind _) ((((behind g f m).read S).bind _).bind _)) ↔ _
    rw [r]
    rcases e with rfl | rfl
    · exact iff_of_true rfl nofun
    · refine iff_of_false (fun h => ?_) fun h => h rfl
      have h : Tree.node (.node ((((behind g f m).read _).bind _).bind _) ((((behind g f m).read _).bind _).bind _)) _ =
        Tree.node (.node ((((behind g f m).read _).bind _).bind _) ((((behind g f m).read _).bind _).bind _)) _ := h
      rw [hf, r₀, r₁] at h
      exact absurd (Tree.node.inj (Tree.node.inj h).1).2 (by intro h; cases h)

end Small

/-! ## Families that decide -/

/-- An order over the fields of `c`. -/
abbrev Order (c : Ty) : Type := List (Leaf c) × List (Leaf c)

/-- **The orders considered**: some fields, the result, and any of the other fields, each once. Unlike in step
REP29 these may be all of them. -/
structure IsOrder (o : Order c) : Prop where
  before : o.1 ∈ parts (Leaf.all c)
  nodup : o.2.Nodup
  apart : ∀ l ∈ o.2, l ∉ o.1

/-- The orders in `F` decide every client that shares the result of a piece in a common environment. -/
def Decides (F : List (Order c)) : Prop :=
  ∀ (d : Tm [] c) (e e' : Tm [.shared c] .bit), (∀ o ∈ F, SameOn d e e' (order o.1 o.2)) →
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t))

/-- **One witness**: two pieces that some order tells apart, so an order of the family does. -/
theorem must {N : Nat} {F : List (Order c)} (hd : Decides F) (f : Leaf c → Field N)
    (p : Piece (Leaf c) × Piece (Leaf c)) {g t : List (Leaf c)} (h : obs f p.1 g t ≠ obs f p.2 g t) :
    ∃ o ∈ F, obs f p.1 o.1 o.2 ≠ obs f p.2 o.1 o.2 :=
  Decidable.byContradiction fun hn => h <| (same_iff ..).mp <| order_of_clients (hd (env f) p.1.tm p.2.tm fun o ho =>
    (same_iff ..).mpr (Decidable.byContradiction fun h => hn ⟨o, ho, h⟩)) g t

/-- The fields before the result are known by their members. -/
theorem same_before {g g' : List (Leaf c)} (hg : g ∈ parts (Leaf.all c)) (hg' : g' ∈ parts (Leaf.all c))
    (h : Same_ g' g) : g' = g := by
  rw [← parts_eq (nodup_all c) hg', ← parts_eq (nodup_all c) hg]
  exact List.filter_congr fun l _ => decide_eq_decide.mpr (h l)

section Families

variable {F : List (Order c)} (hF : ∀ o ∈ F, IsOrder o) (hd : Decides F) {g : List (Leaf c)}
  (hg : g ∈ parts (Leaf.all c))
include hF hd hg

/-- **A tail that isn't empty, up to one field**: every deciding family has it. -/
theorem need_tail {u : List (Leaf c)} {m : Leaf c} (hm : m ∉ g) (hu : u.Nodup) (hug : ∀ l ∈ u, l ∉ g) (hmu : m ∉ u)
    (hne : u ≠ []) : ∃ w, (g, w) ∈ F ∧ without m w = u := by
  obtain ⟨o, ho, h⟩ := must hd (fields g u m) (pieces g m) (g := g) (t := u)
    fun h => (split hm hu hug hmu hne hu hug).mp h ⟨fun _ => Iff.rfl, without_self hmu⟩
  have ⟨h₁, h₂⟩ : o.1 = g ∧ without m o.2 = u := Decidable.byContradiction fun hn =>
    h ((split hm hu hug hmu hne (hF o ho).nodup (hF o ho).apart).mpr fun h =>
      hn ⟨same_before hg (hF o ho).before h.1, h.2⟩)
  exact ⟨o.2, h₁ ▸ ho, h₂⟩

/-- **The result with nothing after it**: every deciding family has it. -/
theorem need_empty : (g, []) ∈ F := by
  have of : ∀ {o : Order c}, o ∈ F → o.1 = g ∧ o.2 = [] → (g, []) ∈ F := fun ho h => h.1 ▸ h.2 ▸ ho
  cases hr : rest g with
  | nil =>
    have all : ∀ a, a ∈ g := fun a => Decidable.byContradiction fun h => by
      have := mem_rest.mpr h
      rw [hr] at this
      exact List.not_mem_nil this
    obtain ⟨o, ho, h⟩ := must hd _ _ (g := g) (t := []) fun h =>
      (full all fun _ h => (List.not_mem_nil h).elim).mp h ⟨fun _ => Iff.rfl, trivial⟩
    refine of ho (Decidable.byContradiction fun hn => h ((full all (hF o ho).apart).mpr fun h => hn ?_))
    refine ⟨same_before hg (hF o ho).before h.1, ?_⟩
    cases ht : o.2 with
    | nil => rfl
    | cons l t =>
      exact ((hF o ho).apart l (ht ▸ List.mem_cons_self) ((h.1 l).mpr (all l))).elim
  | cons a r =>
    have ha : a ∉ g := mem_rest.mp (hr ▸ List.mem_cons_self)
    obtain ⟨o, ho, h⟩ := must hd _ _ (g := g) (t := []) fun h =>
      (bare ha fun _ h => (List.not_mem_nil h).elim).mp h ⟨fun _ => Iff.rfl, rfl⟩
    exact of ho (Decidable.byContradiction fun hn => h ((bare ha (hF o ho).apart).mpr fun h =>
      hn ⟨same_before hg (hF o ho).before h.1, h.2⟩))

/-- **A field after the result**: some order of a deciding family asks for it. -/
theorem need_field {m : Leaf c} (hm : m ∉ g) : ∃ w, (g, w) ∈ F ∧ m ∈ w := by
  by_cases h : ∃ b ∈ rest g, b ≠ m
  · obtain ⟨b, hb, hbm⟩ := h
    obtain ⟨w, hw, e⟩ := need_tail hF hd hg (mem_rest.mp hb) (u := [m]) (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
      (fun l hl => List.mem_singleton.mp hl ▸ hm) (fun h => hbm (List.mem_singleton.mp h)) nofun
    exact ⟨w, hw, (List.mem_filter.mp (e ▸ List.mem_cons_self : m ∈ without b w)).1⟩
  · have only : ∀ a, a ∉ g → a = m := fun a ha => Decidable.byContradiction fun e => h ⟨a, mem_rest.mpr ha, e⟩
    have one : ([m] : List (Leaf c)).Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
    obtain ⟨o, ho, h⟩ := must hd _ _ (g := g) (t := [m]) fun h =>
      (last hm only one fun l hl => List.mem_singleton.mp hl ▸ hm).mp h ⟨fun _ => Iff.rfl, rfl⟩
    have ⟨h₁, h₂⟩ : o.1 = g ∧ o.2 = [m] := Decidable.byContradiction fun hn =>
      h ((last hm only (hF o ho).nodup (hF o ho).apart).mpr fun h => hn ⟨same_before hg (hF o ho).before h.1, h.2⟩)
    exact ⟨o.2, h₁ ▸ ho, h₂ ▸ List.mem_cons_self⟩

end Families

/-- **Which families decide**: those that meet the condition of step REP46, and no others. -/
theorem decides_iff {F : List (Order c)} (hF : ∀ o ∈ F, IsOrder o) : Decides F ↔ Meets F := by
  refine ⟨fun hd g hg => ⟨mem_tailsAt.mpr (need_empty hF hd hg), fun m hm t ht => ?_⟩,
    fun h d e e' hs => (enough h).mp hs⟩
  have hm := mem_rest.mp hm
  have ht := (List.mem_filter.mp ht).1
  constructor
  · by_cases hu : without m t = []
    · exact ⟨[], mem_tailsAt.mpr (need_empty hF hd hg), hu.symm⟩
    · obtain ⟨w, hw, e⟩ := need_tail hF hd hg hm (u := without m t) ((nodup_of_mem_seqs ht).sublist List.filter_sublist)
        (fun l hl => mem_rest.mp (of_mem_seqs ht l (List.mem_filter.mp hl).1))
        (fun h => by simpa using (List.mem_filter.mp h).2) hu
      exact ⟨w, mem_tailsAt.mpr hw, e⟩
  · intro _
    obtain ⟨w, hw, h⟩ := need_field hF hd hg hm
    exact ⟨w, mem_tailsAt.mpr hw, h⟩

/-- **The least number of tests**, for any number of fields. -/
theorem least {F : List (Order c)} (hF : ∀ o ∈ F, IsOrder o) (hd : Decides F) :
    total low (Leaf.all c).length ≤ F.length := FieldsEnv.least ((decides_iff hF).mp hd)

end Cleap.Trace.Obs.Coins.Any.Chain
