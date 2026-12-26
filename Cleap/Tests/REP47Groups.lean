import Cleap.Tests.REP38Four

/-!
# Cleap.Tests.REP47Groups: each group of tests for four shared fields has a witness (step REP47)

doc/TASK-LEAN-AFTER-726.md; results in doc/reports/REPORT-REP47.md. An order asks for some fields `g`, the result, and
more fields: its *tail*. Here a tail may have all the fields that are left, so there are 168 orders for four fields
(`full`), where steps REP29 and REP38 have 108. The *group* of a word `u` and a field `m` has the orders whose tail is `u`
once `m` is taken out (`Req.sees`). All of this holds for four bits in any nesting `c` (`Four c`).

* `requirements`: the 140 groups. For every `g` and every field `m` that is left each word over the others; the result
  with nothing after it; and the one field that is left, if only one is.
* **`witness`**: for each group an environment and two pieces that a client tells apart in the orders of the group and
  in no other of the 168. So each group forces a test (`forced`).
* **`least`**: any family of the 168 orders that decides every client has at least 57.
* `cases_only`: twelve witnesses over four labels are enough for this. `Wit.move` gives the labels any names.
* `always`, `always_count`: the 20 orders that every such family has. `all_hit`: 57 orders that have one of each group.
* Controls: the witness of step REP38 for one field (`one_recovered`), the tails with every field that another one sees
  (`complete_seen`), and all orders but those of one group (`without_group`).

That a family with a test from each group decides is another matter, and isn't proved here.
-/

namespace Cleap.Tests.REP47Groups

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.Coins
open Cleap.Tests.REP38Four

attribute [-instance] Fin.instLinearOrderPackage

/-! ## The witnesses, over the labels -/

section Witnesses

/-- Look at three coins and show nothing. -/
def three : Field := also 0 (also 1 (.wait 2))

/-- `0`, the result, and then `1`, alone or with `2`: `wOne` behind the field `0`. -/
def v11 : Wit := ⟨[0], fun _ => 3, four (.wait 3) (.see 0 (.wait 1) (also 1 (.wait 2))) (.wait 0) three,
  swap 2, by decide⟩
/-- The result and then `0`, `1`, in that order, alone or with `2`. The field `1` looks at `1` first or at `2` first, and
the client sees which only if it knows `1` already. The field `3` leaves nothing to look at. -/
def v02 : Wit := ⟨[], id, four (also 0 (.wait 1))
  (.see 0 (.see 1 (.wait 2) (.see 2 (.wait 3) (.out true))) (.see 2 (.wait 1) (.see 1 (.wait 3) (.out true))))
  (.wait 0) (also 0 (also 1 (also 2 (.wait 3)))), swap 2, by decide⟩

/-- A witness for so many fields before the result, a word of so many after it, and perhaps a field to leave out. The
labels are `0`, `1`, … in this order. -/
structure Case where
  before : Nat
  word : Nat
  skip : Bool
  wit : Wit

def cases : List Case :=
  [⟨0, 0, false, w00⟩, ⟨1, 0, false, w10⟩, ⟨2, 0, false, w20⟩, ⟨3, 0, false, w30⟩, ⟨4, 0, false, w40⟩,
    ⟨3, 1, false, w31⟩, ⟨0, 1, true, wOne⟩, ⟨0, 2, true, v02⟩, ⟨0, 3, true, w03⟩, ⟨1, 1, true, v11⟩, ⟨1, 2, true, w12⟩,
    ⟨2, 1, true, w21⟩]

/-- The tail without the field to leave out. -/
def drop {α : Type} [DecidableEq α] (m : Option α) (t : List α) : List α := t.filter fun l => !decide (some l = m)

/-- The label to leave out. -/
def Case.out (k : Case) : Option (Fin 4) := if k.skip then [0, 1, 2, 3][k.before + k.word]? else none

/-- Whether an order over the labels is in the group. -/
def Case.sees (k : Case) (o : Label) : Bool :=
  decide (o.1.length = k.before) && o.1.all (fun i => decide (i ∈ from_ 0 k.before)) &&
    decide (drop k.out o.2 = from_ k.before k.word)

/-- All 261 orders over the labels, with the fields before the result in any order and any others after it. -/
def every : List Label := (seqs [0, 1, 2, 3] 4).flatMap fun g =>
  (seqs ([0, 1, 2, 3].filter fun i => !decide (i ∈ g)) 4).map (g, ·)

/-- **Each witness tells one group apart**, of all orders over the labels. -/
theorem cases_only : every.length = 261 ∧ ∀ k ∈ cases, ∀ o ∈ every, k.wit.agrees o = !k.sees o := by decide +kernel

theorem mem_every {g t : List (Fin 4)} (hg : g.Nodup) (ht : t.Nodup) (hr : ∀ i ∈ t, i ∉ g) : (g, t) ∈ every := by
  have all : ∀ i : Fin 4, i ∈ [0, 1, 2, 3] := by decide
  have len : ∀ {s : List (Fin 4)}, s.Nodup → s.length ≤ 4 := fun hs =>
    length_le_of_nodup (xs := [0, 1, 2, 3]) hs fun i _ => all i
  refine List.mem_flatMap.mpr ⟨g, mem_seqs_of hg (fun i _ => all i) (len hg), List.mem_map.mpr ⟨t,
    mem_seqs_of ht (fun i hi => List.mem_filter.mpr ⟨all i, ?_⟩) (len ht), rfl⟩⟩
  rw [decide_eq_false (hr i hi)]; rfl

end Witnesses

/-! ## The groups -/

section Groups

variable {c : Ty}

/-- All orders: some fields in one fixed order, the result, and any of the others in any order. -/
def full (c : Ty) : List (Order c) := (parts (Leaf.all c)).flatMap fun g => (seqs (rest g) (rest g).length).map (g, ·)

/-- A group: the fields before the result, a word, and perhaps a field that may stand anywhere in it. -/
structure Req (c : Ty) where
  before : List (Leaf c)
  word : List (Leaf c)
  skip : Option (Leaf c)

/-- Whether an order is in the group. -/
def Req.sees (r : Req c) (o : Order c) : Bool := decide (o.1 = r.before) && decide (drop r.skip o.2 = r.word)

/-- The groups for the fields `g` before the result, with the word over the fields other than `m`. -/
def at_ (g : List (Leaf c)) (m : Leaf c) : List (Req c) :=
  ((seqs (drop (some m) (rest g)) (rest g).length).filter fun u => decide (u ≠ [])).map (⟨g, ·, some m⟩)

/-- **All groups.** -/
def requirements (c : Ty) : List (Req c) := (parts (Leaf.all c)).flatMap fun g =>
  ⟨g, [], none⟩ :: match rest g with
    | [l] => [⟨g, [l], none⟩]
    | r => r.flatMap (at_ g)

/-- What the proofs need to know of a group. -/
def Req.Good (r : Req c) : Prop :=
  r.before ∈ parts (Leaf.all c) ∧ (r.before ++ r.word ++ r.skip.toList).Nodup ∧ (r.before, r.word) ∈ orders c ∧
    r.sees (r.before, r.word) = true ∧
    ∃ k ∈ cases, k.before = r.before.length ∧ k.word = r.word.length ∧ k.skip = r.skip.isSome

instance (r : Req c) : Decidable r.Good := by unfold Req.Good; infer_instance

theorem all_good (h : Four c) : ∀ r ∈ requirements c, r.Good :=
  shapes (M := fun c => ∀ r ∈ requirements c, r.Good)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

theorem mem_full {o : Order c} (h : o ∈ full c) :
    o.1 ∈ parts (Leaf.all c) ∧ o.2.Nodup ∧ ∀ l ∈ o.2, l ∉ o.1 := by
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  exact ⟨hg, nodup_of_mem_seqs ht, fun l hl => mem_rest.mp (of_mem_seqs ht l hl)⟩

/-- **A witness for each group**: two pieces that a client tells apart in the orders of the group, and in no other. -/
theorem witness (h : Four c) {r : Req c} (hr : r ∈ requirements c) :
    ∃ (d : Tm [] c) (e e' : Tm [.shared c] .bit), ∀ q ∈ full c, SameOn d e e' (order q.1 q.2) ↔ r.sees q = false := by
  obtain ⟨hg, hn, _, _, k, hk, kb, kw, ks⟩ := all_good h r hr
  obtain ⟨g, u, m⟩ := r
  obtain ⟨_, hlen, huniq⟩ := before_facts h _ hg
  dsimp only at hg hn kb kw ks hlen huniq
  obtain ⟨π, r', hπ⟩ := names h hn
  have hg' : (from_ 0 g.length).map π.name = g := by
    unfold from_
    rw [List.map_take, List.map_drop, hπ, List.drop_zero, List.append_assoc, List.append_assoc, List.take_left]
  have hu' : (from_ g.length u.length).map π.name = u := by
    unfold from_
    rw [List.map_take, List.map_drop, hπ, List.append_assoc, List.append_assoc, List.drop_left, List.take_left]
  have inj : ∀ {l l' : Leaf c}, π.label l = π.label l' → l = l' := fun {l l'} h => by
    rw [← π.name_label l, h, π.name_label]
  have nodup : ∀ {s : List (Leaf c)}, s.Nodup → (s.map π.label).Nodup := fun hs =>
    List.pairwise_map.mpr (hs.imp fun h e => h (inj e))
  have hm' : m.map π.label = k.out := by
    unfold Case.out
    rw [ks, kb, kw]
    cases m with
    | none => rfl
    | some m =>
      show some (π.label m) = [0, 1, 2, 3][g.length + u.length]?
      have : ([0, 1, 2, 3].map π.name)[g.length + u.length]? = some m := by
        rw [hπ, ← List.length_append, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      rw [List.getElem?_map] at this
      obtain ⟨i, hi, e⟩ := Option.map_eq_some_iff.mp this
      rw [hi, ← e, π.label_name]
  have hdrop : ∀ t : List (Leaf c), drop k.out (t.map π.label) = (drop m t).map π.label := by
    intro t
    unfold drop
    rw [List.filter_map]
    refine congrArg _ (List.filter_congr fun l _ => congrArg _ (decide_eq_decide.mpr ?_))
    rw [← hm']
    cases m with
    | none => exact ⟨nofun, nofun⟩
    | some m => exact ⟨fun e => congrArg some (inj (Option.some.inj e)), fun e => congrArg (Option.map π.label) e⟩
  obtain ⟨d, e, e', hd⟩ := k.wit.move π
  refine ⟨d, e, e', fun ⟨g', t'⟩ hq => ?_⟩
  obtain ⟨hp, ht, hd'⟩ := mem_full hq
  have hd := hd (g'.map π.label, t'.map π.label)
  rw [names_map, names_map] at hd
  have hin : (g'.map π.label, t'.map π.label) ∈ every :=
    mem_every (nodup (before_facts h _ hp).1) (nodup ht) fun i hi hi' => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hi
      obtain ⟨l', hl', e⟩ := List.mem_map.mp hi'
      exact hd' l hl (inj e ▸ hl')
  rw [hd, cases_only.2 k hk _ hin, Bool.not_eq_true']
  suffices e : k.sees (g'.map π.label, t'.map π.label) = Req.sees ⟨g, u, m⟩ (g', t') by rw [e]
  rw [Bool.eq_iff_iff]
  unfold Case.sees Req.sees
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff,
    decide_eq_true_iff, decide_eq_true_iff, List.all_eq_true, hdrop, kb, kw]
  refine Iff.symm ⟨?_, ?_⟩
  · rintro ⟨h₁, h₃⟩
    dsimp only at h₁ h₃
    subst h₁
    refine ⟨⟨List.length_map _, fun i hi => decide_eq_true ?_⟩, ?_⟩
    · have hi : i ∈ g'.map π.label := hi
      exact ((congrArg (List.map π.label) hg'.symm).trans (label_map π _)) ▸ hi
    · rw [h₃]
      exact (congrArg _ hu'.symm).trans (label_map π _)
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    have h₁ : (g'.map π.label).length = g.length := h₁
    rw [List.length_map] at h₁
    refine ⟨huniq g' hp h₁ fun l hl => ?_, ?_⟩
    · have := List.mem_map_of_mem (f := π.name) (of_decide_eq_true (h₂ _ (List.mem_map_of_mem hl)))
      rwa [π.name_label, hg'] at this
    · show drop m t' = u
      rw [← names_map π (drop m t'), h₃, hu']

/-! ## What a family needs -/

/-- **Each group forces a test**: a family of the 168 orders that decides every client has an order of each group. -/
theorem forced (h : Four c) {F : List (Order c)} (hF : ∀ o ∈ F, o ∈ full c) (hd : Decides F) {r : Req c}
    (hr : r ∈ requirements c) : ∃ o ∈ F, r.sees o = true := by
  obtain ⟨d, e, e', he⟩ := witness h hr
  obtain ⟨hg, _, ho, hs, _⟩ := all_good h r hr
  refine Decidable.byContradiction fun hn => ?_
  have agree := fields_iff.mpr (hd d e e' fun q hq => (he q (hF q hq)).mpr
    (Bool.eq_false_iff.mpr fun hs => hn ⟨q, hq, hs⟩)) _ ho
  obtain ⟨ht, hl, _⟩ := mem_orders ho
  have hin : (r.before, r.word) ∈ full c := List.mem_flatMap.mpr ⟨_, hg, List.mem_map.mpr ⟨_,
    mem_seqs_of ht (fun l hl' => mem_rest.mpr (hl l hl'))
      (length_le_of_nodup ht fun l hl' => mem_rest.mpr (hl l hl')), rfl⟩⟩
  rw [(he _ hin).mp agree] at hs
  cases hs

/-- Disjoint groups: for each `g` those of the first field that is left. -/
def blocks (c : Ty) : List (List (Order c)) := ((parts (Leaf.all c)).flatMap fun g =>
  (⟨g, [], none⟩ : Req c) :: match rest g with
    | [] => []
    | [l] => [⟨g, [l], none⟩]
    | m :: _ => at_ g m).map fun r => (full c).filter r.sees

theorem blocks_facts (h : Four c) : (blocks c).flatten.Nodup ∧ (blocks c).length = 57 ∧
    ∀ b ∈ blocks c, ∃ r ∈ requirements c, b = (full c).filter r.sees := by
  refine ⟨?_, ?_, fun b hb => ?_⟩
  · exact shapes (M := fun c => (blocks c).flatten.Nodup)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
  · exact shapes (M := fun c => (blocks c).length = 57)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    refine ⟨r, ?_, rfl⟩
    obtain ⟨g, hg, hr⟩ := List.mem_flatMap.mp hr
    refine List.mem_flatMap.mpr ⟨g, hg, ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    refine List.mem_cons_of_mem _ ?_
    revert hr
    match rest g with
    | [] => exact fun hr => (List.not_mem_nil hr).elim
    | [l] => exact id
    | m :: m' :: s => exact fun hr => List.mem_flatMap.mpr ⟨m, List.mem_cons_self, hr⟩

/-- **The lower bound**: at least 57 of the 168 orders. -/
theorem least (h : Four c) {F : List (Order c)} (hF : ∀ o ∈ F, o ∈ full c) (hd : Decides F) : 57 ≤ F.length := by
  obtain ⟨hn, hl, hb⟩ := blocks_facts h
  refine hl ▸ hits hn fun b hm => ?_
  obtain ⟨r, hr, rfl⟩ := hb b hm
  obtain ⟨o, ho, hs⟩ := forced h hF hd hr
  exact ⟨o, List.mem_filter.mpr ⟨hF o ho, hs⟩, ho⟩

/-- **The numbers**: 168 orders with the 108 of step REP29 among them, and 140 groups. -/
theorem counts (h : Four c) : (full c).Nodup ∧ (full c).length = 168 ∧ (∀ o ∈ orders c, o ∈ full c) ∧
    (requirements c).length = 140 :=
  shapes (M := fun c => (full c).Nodup ∧ (full c).length = 168 ∧ (∀ o ∈ orders c, o ∈ full c) ∧
      (requirements c).length = 140)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-- **Which orders no family can do without**: those of the groups that leave no field out. These are the result with
nothing after it, and the one field that is left. In step REP38, among 108 orders, there are 80 such orders. -/
theorem always (h : Four c) {F : List (Order c)} (hF : ∀ o ∈ F, o ∈ full c) (hd : Decides F) {g u : List (Leaf c)}
    (hr : ⟨g, u, none⟩ ∈ requirements c) : (g, u) ∈ F := by
  obtain ⟨⟨g', t⟩, ho, hs⟩ := forced h hF hd hr
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hs
  have h₁ : g' = g := of_decide_eq_true h₁
  have h₂ : drop none t = u := of_decide_eq_true h₂
  have e : drop none t = t := List.filter_eq_self.mpr fun _ _ => rfl
  rw [← h₁, ← h₂, e]
  exact ho

/-- There are 20 of them. -/
theorem always_count (h : Four c) : ((requirements c).filter fun r => r.skip.isNone).length = 20 :=
  shapes (M := fun c => ((requirements c).filter fun r => r.skip.isNone).length = 20)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-! ## Controls -/

/-- Tails for the fields that are left, from doc/REVIEW-LEAN-AFTER-726.md. -/
def tails {α : Type} : List α → List (List α)
  | [] => [[]]
  | [a] => [[], [a]]
  | [a, b] => [[], [a, b]]
  | [a, b, c] => [[], [c, b, a], [a, b], [a, c], [b, c]]
  | [a, b, c, d] => [[], [b, a], [b, d], [c, a], [c, b], [c, d], [d, a], [a, b, c], [a, d, b], [a, d, c], [d, b, c],
      [b, a, c, d], [b, d, c, a], [c, a, b, d], [c, d, b, a], [d, a, c, b]]
  | _ => []

/-- **The groups force no more than 57**: these 57 orders have one of each group. Whether they decide is a question of
sufficiency, which this module doesn't answer. -/
theorem all_hit (h : Four c) : ∃ F : List (Order c), F.length = 57 ∧ (∀ o ∈ F, o ∈ full c) ∧
    ∀ r ∈ requirements c, ∃ o ∈ F, r.sees o = true :=
  ⟨(parts (Leaf.all c)).flatMap fun g => (tails (rest g)).map (g, ·),
    shapes (M := fun c =>
      let F := (parts (Leaf.all c)).flatMap fun g => (tails (rest g)).map (g, ·)
      F.length = 57 ∧ (∀ o ∈ F, o ∈ full c) ∧ ∀ r ∈ requirements c, ∃ o ∈ F, r.sees o = true)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h⟩

/-- **The control of step REP38**: its witness for one field sees the same three orders among all 168, so the complete
tails add none. -/
theorem one_recovered : ∀ o ∈ every, wOne.agrees o = !(decide (o ∈ [([], [0]), ([], [0, 1]), (([], [1, 0]) : Label)])) := by
  decide +kernel

/-- **A complete tail can be the one that sees a difference**: the witness for the result and then three fields has four
more orders, each with all four fields. Step REP38's 108 orders have only the first of these five. -/
theorem complete_seen : (every.filter fun o => !w03.agrees o) =
    [([], [0, 1, 2]), ([], [0, 1, 2, 3]), ([], [0, 1, 3, 2]), ([], [0, 3, 1, 2]), ([], [3, 0, 1, 2])] := by decide +kernel

/-- **The adverse control**: all orders but those of one group don't decide, whichever group it is. -/
theorem without_group (h : Four c) {r : Req c} (hr : r ∈ requirements c) :
    ¬ Decides ((full c).filter fun o => !r.sees o) := by
  intro hd
  obtain ⟨o, ho, hs⟩ := forced h (fun o ho => (List.mem_filter.mp ho).1) hd hr
  have := (List.mem_filter.mp ho).2
  rw [hs] at this
  cases this

/-- **The first failure**: in this witness the field `1` reads the coins in one of two orders. If it reads them in one
order only, no order over the labels tells the pieces apart. -/
example : ∀ o ∈ every, Wit.agrees ⟨[], id, four (also 0 (.wait 1)) (also 0 (.see 1 (.wait 2) (.see 2 (.wait 3) (.out true))))
    (.wait 0) (also 0 (also 1 (also 2 (.wait 3)))), swap 2, by decide⟩ o = true := by decide +kernel

end Groups

/-- info: 'Cleap.Tests.REP47Groups.cases_only' depends on axioms: [propext] -/
#guard_msgs in #print axioms cases_only
/-- info: 'Cleap.Tests.REP47Groups.witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms witness
/-- info: 'Cleap.Tests.REP47Groups.forced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms forced
/-- info: 'Cleap.Tests.REP47Groups.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least
/-- info: 'Cleap.Tests.REP47Groups.always' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms always
/-- info: 'Cleap.Tests.REP47Groups.counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms counts
/-- info: 'Cleap.Tests.REP47Groups.all_hit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms all_hit
/-- info: 'Cleap.Tests.REP47Groups.without_group' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms without_group

end Cleap.Tests.REP47Groups
