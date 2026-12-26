import Cleap.Bridge.REP46Bound
import Cleap.Tests.REP47Groups

/-!
# Cleap.Tests.REP58Join: 57 is the least number of tests for four shared fields (step REP58)

doc/TASK-LEAN-AFTER-754.md; results in doc/reports/REPORT-REP58.md. Step REP46 has a condition that makes a family of
orders enough (`Meets`), and step REP47 has the groups of orders that each force a test (`requirements`). Here `Hits` says
that a family has an order of each group.

* **`meets_iff`**: the two say the same, for any number of fields, if each tail asks for new fields only, each once.
* **`decides_iff`**: a family of the 168 orders for four fields decides every client exactly if it has an order of each
  group. **`minimum`**: 57 is the least number.
* `decides_canon`, **`decides_iff_any`**: also for orders that ask for the fields before the result in any order, or more
  than once. They count as the order of the 168 that asks for the same fields.
* **`forced_iff`**: 20 orders are in every deciding family, and no others. Without any other one the remaining 167 decide.
* Controls: `without_single`, `repeated`, `other_order` and `twice`.
-/

namespace Cleap.Tests.REP58Join

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Tests.REP38Four Cleap.Tests.REP47Groups

variable {c : Ty}

/-! ## The two conditions -/

/-- **The family has an order of each group.** -/
def Hits (F : List (Order c)) : Prop := ∀ r ∈ requirements c, ∃ o ∈ F, r.sees o = true

theorem drop_none {α : Type} [DecidableEq α] (t : List α) : drop none t = t := List.filter_eq_self.mpr fun _ _ => rfl

theorem drop_some {α : Type} [DecidableEq α] (m : α) (t : List α) : drop (some m) t = without m t :=
  List.filter_congr fun _ _ => congrArg _ (decide_eq_decide.mpr ⟨Option.some.inj, congrArg some⟩)

theorem sees_iff {r : Req c} {o : Order c} : r.sees o = true ↔ o.1 = r.before ∧ drop r.skip o.2 = r.word := by
  unfold Req.sees
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]

/-- The groups, one kind after another. -/
theorem mem_requirements {r : Req c} : r ∈ requirements c ↔ r.before ∈ parts (Leaf.all c) ∧
    (r.word = [] ∧ r.skip = none ∨ (∃ l, rest r.before = [l] ∧ r.word = [l] ∧ r.skip = none) ∨
      2 ≤ (rest r.before).length ∧ r.word ≠ [] ∧ ∃ m ∈ rest r.before, r.skip = some m ∧
        r.word ∈ seqs (without m (rest r.before)) (rest r.before).length) := by
  obtain ⟨g, u, s⟩ := r
  have key : ⟨g, u, s⟩ ∈ requirements c ↔ g ∈ parts (Leaf.all c) ∧ ((⟨g, u, s⟩ : Req c) = ⟨g, [], none⟩ ∨
      ⟨g, u, s⟩ ∈ (match rest g with
        | [l] => [(⟨g, [l], none⟩ : Req c)]
        | r => r.flatMap (at_ g))) := by
    refine List.mem_flatMap.trans ⟨?_, fun ⟨hg, h⟩ => ⟨g, hg, List.mem_cons.mpr h⟩⟩
    rintro ⟨g', hg, h⟩
    have e : g = g' := by
      rcases List.mem_cons.mp h with h | h
      · exact congrArg Req.before h
      · revert h
        split
        · exact fun h => congrArg Req.before (List.mem_singleton.mp h)
        · intro h
          obtain ⟨m, _, h⟩ := List.mem_flatMap.mp h
          obtain ⟨_, _, h⟩ := List.mem_map.mp h
          exact (congrArg Req.before h).symm
    subst e
    exact ⟨hg, List.mem_cons.mp h⟩
  refine key.trans (and_congr Iff.rfl (or_congr ?_ ?_))
  · exact ⟨fun h => ⟨congrArg Req.word h, congrArg Req.skip h⟩, fun ⟨h, h'⟩ => by cases h; cases h'; rfl⟩
  · show _ ↔ (∃ l, rest g = [l] ∧ u = [l] ∧ s = none) ∨ 2 ≤ (rest g).length ∧ u ≠ [] ∧ ∃ m ∈ rest g, s = some m ∧
        u ∈ seqs (without m (rest g)) (rest g).length
    split
    · next l hl =>
      refine List.mem_singleton.trans ⟨fun h => .inl ⟨l, hl, congrArg Req.word h, congrArg Req.skip h⟩, ?_⟩
      rintro (⟨l', h, rfl, rfl⟩ | ⟨h, _⟩)
      · cases (hl.symm.trans h); rfl
      · rw [hl] at h; exact absurd h (Nat.not_succ_le_self 1)
    · next hne =>
      constructor
      · intro h
        obtain ⟨m, hm, h⟩ := List.mem_flatMap.mp h
        obtain ⟨u', hu, h⟩ := List.mem_map.mp h
        cases h
        obtain ⟨hu, hn⟩ := List.mem_filter.mp hu
        refine .inr ⟨?_, of_decide_eq_true hn, m, hm, rfl, drop_some m (rest g) ▸ hu⟩
        match hr : rest g with
        | [] => rw [hr] at hm; cases hm
        | [l] => exact (hne l hr).elim
        | _ :: _ :: _ => exact Nat.le_add_left ..
      · rintro (⟨l, h, _⟩ | ⟨_, hn, m, hm, rfl, hu⟩)
        · exact (hne l h).elim
        · exact List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr ⟨u, List.mem_filter.mpr
            ⟨(drop_some m (rest g)).symm ▸ hu, decide_eq_true hn⟩, rfl⟩⟩

theorem without_nil {α : Type} [DecidableEq α] {m : α} {t : List α} (h : ∀ x ∈ t, x = m) : without m t = [] := by
  match e : without m t with
  | [] => rfl
  | x :: l =>
    have hx := mem_without.mp (e ▸ List.mem_cons_self : x ∈ without m t)
    exact (hx.2 (h x hx.1)).elim

/-- A family with an order of each group meets the condition, whatever else it has. -/
theorem hits_meets {F : List (Order c)} (h : Hits F) : Meets F := by
  intro g hg
  have h₀ : [] ∈ tailsAt F g := by
    obtain ⟨⟨g', t⟩, ho, hs⟩ := h ⟨g, [], none⟩ (mem_requirements.mpr ⟨hg, .inl ⟨rfl, rfl⟩⟩)
    obtain ⟨e, e'⟩ := sees_iff.mp hs
    cases e
    cases (drop_none t).symm.trans e'
    exact mem_tailsAt.mpr ho
  refine ⟨h₀, fun m hm t ht => ?_⟩
  obtain ⟨ht, _⟩ := List.mem_filter.mp ht
  have hd := nodup_of_mem_seqs ht
  have hin := of_mem_seqs ht
  match hr : rest g with
  | [] => rw [hr] at hm; cases hm
  | [l] =>
    rw [hr] at hm hin
    cases List.mem_singleton.mp hm
    obtain ⟨⟨g', w⟩, ho, hs⟩ := h ⟨g, [m], none⟩ (mem_requirements.mpr ⟨hg, .inr (.inl ⟨m, hr, rfl, rfl⟩)⟩)
    obtain ⟨e, e'⟩ := sees_iff.mp hs
    cases e
    cases (drop_none w).symm.trans e'
    refine ⟨⟨[], h₀, ?_⟩, fun _ => ⟨[m], mem_tailsAt.mpr ho, List.mem_cons_self⟩⟩
    exact (without_nil nofun).trans (without_nil fun x hx => List.mem_singleton.mp (hin x hx)).symm
  | a :: b :: l =>
    have h₂ : 2 ≤ (rest g).length := by rw [hr]; exact Nat.le_add_left ..
    have hit : ∀ {m u}, m ∈ rest g → u ≠ [] → u ∈ seqs (without m (rest g)) (rest g).length →
        ∃ w ∈ tailsAt F g, without m w = u := fun {m u} hm hu hu' => by
      obtain ⟨⟨g', w⟩, ho, hs⟩ := h ⟨g, u, some m⟩ (mem_requirements.mpr ⟨hg, .inr (.inr ⟨h₂, hu, m, hm, rfl, hu'⟩)⟩)
      obtain ⟨e, e'⟩ := sees_iff.mp hs
      cases e
      exact ⟨w, mem_tailsAt.mpr ho, (drop_some m w).symm.trans e'⟩
    constructor
    · by_cases e : without m t = []
      · exact ⟨[], h₀, e.symm⟩
      · exact hit hm e (mem_seqs_of (hd.sublist List.filter_sublist)
          (fun x hx => mem_without.mpr ⟨hin x (mem_without.mp hx).1, (mem_without.mp hx).2⟩)
          (Nat.le_trans List.filter_sublist.length_le (length_le_of_nodup hd hin)))
    · intro _
      obtain ⟨m', hm', ne⟩ : ∃ m' ∈ rest g, m ≠ m' := by
        have hn := rest_nodup g
        rw [hr] at hn ⊢
        by_cases e : m = a
        · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, fun e' =>
            (List.nodup_cons.mp hn).1 (e ▸ e' ▸ List.mem_cons_self)⟩
        · exact ⟨a, List.mem_cons_self, e⟩
      obtain ⟨w, hw, e⟩ := hit (u := [m]) hm' nofun (mem_seqs_of (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
        (fun x hx => List.mem_singleton.mp hx ▸ mem_without.mpr ⟨hm, ne⟩) (Nat.le_of_succ_le h₂))
      exact ⟨w, hw, (mem_without.mp (e ▸ List.mem_cons_self : m ∈ without m' w)).1⟩

/-- The tail asks for fields that aren't known yet, each once. -/
def Fresh (o : Order c) : Prop := o.2.Nodup ∧ ∀ l ∈ o.2, l ∉ o.1

/-- **REP46's condition and REP47's groups say the same**, for any number of fields. -/
theorem meets_iff {F : List (Order c)} (hF : ∀ o ∈ F, Fresh o) : Meets F ↔ Hits F := by
  constructor
  · intro h r hr
    obtain ⟨g, u, s⟩ := r
    obtain ⟨hg, hr⟩ := mem_requirements.mp hr
    dsimp only at hg hr
    obtain ⟨h₀, H⟩ := h g hg
    rcases hr with ⟨rfl, rfl⟩ | ⟨l, hl, rfl, rfl⟩ | ⟨h₂, _, m, hm, rfl, hu⟩
    · exact ⟨_, mem_tailsAt.mp h₀, sees_iff.mpr ⟨rfl, rfl⟩⟩
    · -- One field is left. A fresh tail with it is this field alone.
      have hm : l ∈ rest g := hl ▸ List.mem_cons_self
      obtain ⟨w, hw, hlw⟩ := (H l hm [l] (List.mem_filter.mpr ⟨mem_seqs_of (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
        (fun x hx => List.mem_singleton.mp hx ▸ hm) (by rw [hl]; exact Nat.le_refl _), rfl⟩)).2 List.mem_cons_self
      obtain ⟨hn, hin⟩ := hF _ (mem_tailsAt.mp hw)
      have only : ∀ x ∈ w, x = l := fun x hx => List.mem_singleton.mp (hl ▸ mem_rest.mpr (hin x hx))
      have : w = [l] := by
        match w, hlw, hn, only with
        | [x], _, _, only => rw [only x List.mem_cons_self]
        | x :: y :: _, _, hn, only =>
          exact ((List.nodup_cons.mp hn).1 (only x List.mem_cons_self ▸ only y (List.mem_cons_of_mem _
            List.mem_cons_self) ▸ List.mem_cons_self)).elim
      exact ⟨_, mem_tailsAt.mp hw, sees_iff.mpr ⟨rfl, (drop_none w).trans this⟩⟩
    · have hin := of_mem_seqs hu
      have hd := nodup_of_mem_seqs hu
      have short : u.length < (rest g).length := by
        rw [← without_length (rest_nodup g) hm]
        exact Nat.lt_succ_of_le (length_le_of_nodup hd hin)
      obtain ⟨w, hw, e⟩ := (H m hm u (List.mem_filter.mpr ⟨mem_seqs_of hd (fun z hz => (mem_without.mp (hin z hz)).1)
        (Nat.le_of_lt short), by rw [decide_eq_true short, Bool.or_true]⟩)).1
      exact ⟨_, mem_tailsAt.mp hw, sees_iff.mpr ⟨rfl, (drop_some m w).trans
        (e.trans (without_self fun h => (mem_without.mp (hin m h)).2 rfl))⟩⟩
  · exact hits_meets

/-! ## Four fields -/

theorem fresh_full {o : Order c} (h : o ∈ full c) : Fresh o := (mem_full h).2

/-- **Exactly these families of the 168 orders decide every client**, in every nesting of four bits. -/
theorem decides_iff (h : Four c) {F : List (Order c)} (hF : ∀ o ∈ F, o ∈ full c) : Decides F ↔ Hits F :=
  ⟨fun hd _ hr => forced h hF hd hr, fun hh _ _ _ hs => (enough (hits_meets hh)).mp hs⟩

/-- The same with REP46's condition. So for four fields this condition is needed as well. -/
theorem decides_iff_meets (h : Four c) {F : List (Order c)} (hF : ∀ o ∈ F, o ∈ full c) : Decides F ↔ Meets F :=
  (decides_iff h hF).trans (meets_iff fun o ho => fresh_full (hF o ho)).symm

/-- **57 is the least number**: some 57 of the 168 orders decide every client, and no fewer do. -/
theorem minimum (h : Four c) : (∃ F : List (Order c), F.length = 57 ∧ (∀ o ∈ F, o ∈ full c) ∧ Decides F) ∧
    ∀ F : List (Order c), (∀ o ∈ F, o ∈ full c) → Decides F → 57 ≤ F.length :=
  have ⟨F, hl, hF, hh⟩ := all_hit h
  ⟨⟨F, hl, hF, (decides_iff h hF).mpr hh⟩, fun _ hF hd => least h hF hd⟩

/-! ## Orders outside of the 168 -/

/-- The order of the 168 with the same fields before the result. -/
def canon (o : Order c) : Order c := ((Leaf.all c).filter fun l => decide (l ∈ o.1), o.2)

theorem same_canon {d : Tm [] c} {e e' : Tm [.shared c] .bit} (o : Order c) :
    SameOn d e e' (order (canon o).1 (canon o).2) ↔ SameOn d e e' (order o.1 o.2) :=
  have h₁ : ∀ l ∈ (canon o).1, l ∈ o.1 := fun _ hl => of_decide_eq_true (List.mem_filter.mp hl).2
  have h₂ : ∀ l ∈ o.1, l ∈ (canon o).1 := fun l hl => List.mem_filter.mpr ⟨l.mem_all, decide_eq_true hl⟩
  ⟨before h₁ h₂, before h₂ h₁⟩

theorem canon_full {o : Order c} (h : Fresh o) : canon o ∈ full c := by
  have hr : ∀ l ∈ o.2, l ∈ rest (canon o).1 := fun l hl => mem_rest.mpr fun h' =>
    h.2 l hl (of_decide_eq_true (List.mem_filter.mp h').2)
  exact List.mem_flatMap.mpr ⟨_, filter_parts _ _, List.mem_map.mpr
    ⟨o.2, mem_seqs_of h.1 hr (length_le_of_nodup h.1 hr), rfl⟩⟩

theorem decides_canon {F : List (Order c)} : Decides (F.map canon) ↔ Decides F := by
  unfold Decides
  refine forall_congr' fun d => forall_congr' fun e => forall_congr' fun e' => imp_congr ?_ Iff.rfl
  exact ⟨fun h o ho => (same_canon o).mp (h _ (List.mem_map_of_mem ho)), fun h o ho => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho
    exact (same_canon q).mpr (h q hq)⟩

/-- **The fields before the result in any order, or more than once.** What counts is which fields they are. -/
theorem decides_iff_any (h : Four c) {F : List (Order c)} (hF : ∀ o ∈ F, Fresh o) :
    (Decides F ↔ Hits (F.map canon)) ∧ (Decides F → 57 ≤ F.length) := by
  have hF' : ∀ o ∈ F.map canon, o ∈ full c := fun o ho => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho
    exact canon_full (hF q hq)
  exact ⟨decides_canon.symm.trans (decides_iff h hF'), fun hd =>
    List.length_map (f := canon) (as := F) ▸ least h hF' (decides_canon.mpr hd)⟩

/-! ## Which orders are forced one by one -/

theorem full_decides (h : Four c) : Decides (full c) := by
  obtain ⟨F, _, hF, hh⟩ := all_hit h
  exact (decides_iff h fun _ h => h).mpr fun r hr => let ⟨o, ho, hs⟩ := hh r hr; ⟨o, hF o ho, hs⟩

/-- Without an order that isn't a group by itself, each group still has an order. -/
theorem spare : ∀ r ∈ requirements c, r.skip ≠ none → ∀ o : Order c, ∃ q ∈ full c, q ≠ o ∧ r.sees q = true := by
  have two : ∀ r ∈ requirements c, ∀ m, r.skip = some m → (r.before, r.word) ∈ full c ∧ (r.before, m :: r.word) ∈ full c ∧
      r.sees (r.before, r.word) = true ∧ r.sees (r.before, m :: r.word) = true := by
    intro r hr m hm
    obtain ⟨hg, hr⟩ := mem_requirements.mp hr
    rcases hr with ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, m', hm', e, hu⟩
    · rw [hm] at e; cases e
    · rw [hm] at e; cases e
    cases hm.symm.trans e
    have hd := nodup_of_mem_seqs hu
    have hin := fun x hx => mem_without.mp (of_mem_seqs hu x hx)
    have hno : m ∉ r.word := fun h => (hin m h).2 rfl
    have put : ∀ {t : List (Leaf c)}, t.Nodup → (∀ x ∈ t, x ∈ rest r.before) → (r.before, t) ∈ full c := fun hd hx =>
      List.mem_flatMap.mpr ⟨_, hg, List.mem_map.mpr ⟨_, mem_seqs_of hd hx (length_le_of_nodup hd hx), rfl⟩⟩
    refine ⟨put hd fun x hx => (hin x hx).1, put (List.nodup_cons.mpr ⟨hno, hd⟩) fun x hx => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hm'
      · exact (hin x hx).1
    · exact sees_iff.mpr ⟨rfl, by rw [hm, drop_some]; exact without_self hno⟩
    · refine sees_iff.mpr ⟨rfl, ?_⟩
      rw [hm, drop_some, without, List.filter_cons, decide_eq_true rfl]
      exact without_self hno
  intro r hr hs o
  match hm : r.skip with
  | none => exact (hs hm).elim
  | some m =>
    obtain ⟨h₁, h₂, s₁, s₂⟩ := two r hr m hm
    by_cases e : (r.before, r.word) = o
    · refine ⟨_, h₂, fun e' => ?_, s₂⟩
      have := congrArg List.length (Prod.mk.inj (e.trans e'.symm)).2
      exact absurd this (Nat.ne_of_lt (Nat.lt_succ_self _))
    · exact ⟨_, h₁, e, s₁⟩

deriving instance DecidableEq for Req

/-- **Exactly 20 orders are in every deciding family**: those that are a group by themselves. Without any other one the
remaining orders decide. -/
theorem forced_iff (h : Four c) {o : Order c} :
    (∀ F : List (Order c), (∀ q ∈ F, q ∈ full c) → Decides F → o ∈ F) ↔ ⟨o.1, o.2, none⟩ ∈ requirements c := by
  constructor
  · intro hall
    refine Decidable.byContradiction fun hn => ?_
    let F := (full c).filter fun q => !decide (q = o)
    have hF : ∀ q ∈ F, q ∈ full c := fun q hq => (List.mem_filter.mp hq).1
    have hin : o ∈ F := hall F hF ((decides_iff h hF).mpr fun r hr => ?_)
    · have := (List.mem_filter.mp hin).2
      rw [decide_eq_true rfl] at this
      cases this
    have use : ∀ {q}, q ∈ full c → q ≠ o → r.sees q = true → ∃ q ∈ F, r.sees q = true := fun hq ne hs =>
      ⟨_, List.mem_filter.mpr ⟨hq, by rw [decide_eq_false ne]; rfl⟩, hs⟩
    match hm : r.skip with
    | none =>
      obtain ⟨q, hq, hs⟩ := forced h (fun _ h => h) (full_decides h) hr
      refine use hq (fun e => hn ?_) hs
      obtain ⟨e₁, e₂⟩ := sees_iff.mp hs
      rw [hm, drop_none] at e₂
      rw [← e, e₁, e₂, ← hm]
      exact hr
    | some m =>
      obtain ⟨q, hq, ne, hs⟩ := spare r hr (by rw [hm]; nofun) o
      exact use hq ne hs
  · exact fun hr F hF hd => always h hF hd hr

/-- There are 20 of these orders, and 148 others. -/
theorem forced_count (h : Four c) : ((full c).filter fun o => decide (⟨o.1, o.2, none⟩ ∈ requirements c)).length = 20 :=
  shapes (M := fun c => ((full c).filter fun o => decide (⟨o.1, o.2, none⟩ ∈ requirements c)).length = 20)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-! ## Controls -/

/-- **The one field that is left is missing**: then the family doesn't decide, whatever else it has. -/
theorem without_single (h : Four c) {F : List (Order c)} (hF : ∀ o ∈ F, o ∈ full c) {g : List (Leaf c)} {l : Leaf c}
    (hg : g ∈ parts (Leaf.all c)) (hl : rest g = [l]) (hn : (g, [l]) ∉ F) : ¬ Decides F := fun hd =>
  hn (always h hF hd (mem_requirements.mpr ⟨hg, .inr (.inl ⟨l, hl, rfl, rfl⟩)⟩))

/-- **Orders written more than once** change nothing: only which orders are there counts. -/
theorem repeated {F F' : List (Order c)} (h : ∀ o, o ∈ F ↔ o ∈ F') : Decides F ↔ Decides F' :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    imp_congr (forall_congr' fun o => imp_congr (h o) Iff.rfl) Iff.rfl

/-- Four bits in a row, and the names of its fields. -/
abbrev Row : Ty := .pair .bit (.pair .bit (.pair .bit .bit))
def x₁ : Leaf Row := .fst .bit
def x₂ : Leaf Row := .snd (.fst .bit)
def x₃ : Leaf Row := .snd (.snd (.fst .bit))
def x₄ : Leaf Row := .snd (.snd (.snd .bit))

/-- **An order that isn't one of the 168.** In place of `x₁, x₂, y` the family asks for `x₂, x₁, y`. It decides, and
taken as it stands it has no order of that group. So `decides_iff` needs that the orders are among the 168, and
`decides_iff_any` doesn't. -/
theorem other_order : let F := (full Row).map fun o => if o = ([x₁, x₂], []) then ([x₂, x₁], []) else o
    Decides F ∧ ¬ Hits F := by
  intro F
  have hc : F.map canon = full Row := by decide +kernel
  refine ⟨decides_canon.mp (hc ▸ full_decides rfl), fun h => ?_⟩
  have : ∃ r ∈ requirements Row, ∀ o ∈ F, r.sees o = false := by decide +kernel
  obtain ⟨r, hr, hn⟩ := this
  obtain ⟨o, ho, hs⟩ := h r hr
  rw [hn o ho] at hs
  cases hs

/-- **A tail with a field twice**: with one field left REP46's condition accepts it, and no group does. So `meets_iff` needs
fresh tails. -/
theorem twice : let F : List (Order (.pair .bit .bit)) := [([], []), ([], [.fst .bit, .snd .bit]), ([.fst .bit], []),
      ([.fst .bit], [.snd .bit, .snd .bit]), ([.snd .bit], []), ([.snd .bit], [.fst .bit]),
      ([.fst .bit, .snd .bit], [])]
    Meets F ∧ ¬ Hits F := by
  intro F
  refine ⟨fun g hg => passes_iff.mp ?_, fun h => ?_⟩
  · have : ∀ g ∈ parts (Leaf.all (.pair .bit .bit)), passes (tailsAt F g) (afters g) (rest g) = true := by decide +kernel
    exact this g hg
  · obtain ⟨o, ho, hs⟩ := h ⟨[.fst .bit], [.snd .bit], none⟩ (by decide +kernel)
    have : ∀ o ∈ F, Req.sees ⟨[.fst .bit], [.snd .bit], none⟩ o = false := by decide +kernel
    rw [this o ho] at hs
    cases hs

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP58Join.meets_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms meets_iff
/-- info: 'Cleap.Tests.REP58Join.decides_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decides_iff
/-- info: 'Cleap.Tests.REP58Join.minimum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms minimum
/-- info: 'Cleap.Tests.REP58Join.decides_iff_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decides_iff_any
/-- info: 'Cleap.Tests.REP58Join.forced_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms forced_iff
/-- info: 'Cleap.Tests.REP58Join.forced_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms forced_count
/-- info: 'Cleap.Tests.REP58Join.without_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms without_single
/-- info: 'Cleap.Tests.REP58Join.other_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms other_order
/-- info: 'Cleap.Tests.REP58Join.twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twice

end Cleap.Tests.REP58Join
