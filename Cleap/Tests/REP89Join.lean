import Cleap.Bridge.REP43Toss
import Cleap.Tests.REP71Extra
import Cleap.Tests.REP72Seven
import Cleap.Tests.REP74Absent
import Cleap.Tests.REP78Seven

/-!
# Cleap.Tests.REP89Join: seven shared fields need at least 6,398 orders (step REP89)

doc/TASK-LEAN-AFTER-928.md, doc/NOTE-ONE-EXTRA-TAIL.md; results in doc/reports/REPORT-REP89.md. Step REP78 has 1,958
tails as the least number that is possible for seven fields. Here that number is excluded.

* **`complete`**: the premise of step REP74 holds. Its six tables are all normal tight tables for six fields. Step REP62
  found that there are six, and those of step REP74 are six different ones, so they are the same.
* **`two_more`**: a table with 1,958 tails has one extra list, by step REP71. It isn't one of the tails, or it is the empty
  tail. Step REP74 excludes the first and step REP72 the second.
* **`seven_lower`**: so 6,398 orders are needed, whatever orders they are. `nothing_gained`: those that say the same count
  once.
* Controls. `both_kinds`: with four fields both kinds of tables with one tail too many exist, and no tail of theirs can be
  left out. So the join needs both steps. **`missing`**: without any one of the six tables the premise of step REP74 is
  false. **`wrong_letters`**: so it is with two letters exchanged in one of them. That table is tight, but not normal.
  **`outside`**: a client that tosses a coin of its own does the work of two orders. So the bound is about orders, and a
  count of any clients has no such bound.
-/

namespace Cleap.Tests.REP89Join

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.Coins.Any.Chain
open Cleap.Trace.Obs.FieldsEnv.Extra (OneMore extra clean clean_oneMore)
open Cleap.Tests.REP62Six (S₆ good₆ found_six)
open Cleap.Tests.REP74 (six tails six_tight)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## The six tables are all -/

/-- Different things that each have a partner of their own in `r`: the partners, listed. -/
theorem partners {β γ : Type} {R : β → γ → Prop} {r : List γ} : ∀ {l : List β}, (∀ b ∈ l, ∃ c ∈ r, R b c) →
    (l.Pairwise fun b b' => ∀ c, R b c → ¬ R b' c) →
    ∃ m : List γ, m.length = l.length ∧ m.Nodup ∧ ∀ c ∈ m, c ∈ r ∧ ∃ b ∈ l, R b c
  | [], _, _ => ⟨[], rfl, .nil, nofun⟩
  | b :: l, h, d => by
    obtain ⟨d₁, d₂⟩ := List.pairwise_cons.mp d
    obtain ⟨c, hc, hb⟩ := h b List.mem_cons_self
    obtain ⟨m, hl, hn, hm⟩ := partners (fun b hb => h b (List.mem_cons_of_mem _ hb)) d₂
    refine ⟨c :: m, congrArg (· + 1) hl, List.nodup_cons.mpr ⟨fun hc' => ?_, hn⟩, fun x hx => ?_⟩
    · obtain ⟨_, b', hb', e⟩ := hm c hc'
      exact d₁ b' hb' c hb e
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hc, b, List.mem_cons_self, hb⟩
      · obtain ⟨h₁, b', hb', e⟩ := hm x hx
        exact ⟨h₁, b', List.mem_cons_of_mem _ hb', e⟩

/-- No two of the six have the same words, and each word of a tree is one of its 326. -/
theorem six_apart : (six.Pairwise fun t t' => ¬ ∀ w ∈ tails t, w ∈ tails t') ∧
    ∀ t ∈ six, t.all (fun w => (tails t).contains w) = true := by decide +kernel

theorem nth_mem {β : Type} (d : β) : ∀ {l : List β} {x : β}, x ∈ l → ∃ b < l.length, Absent.nth d l b = x
  | _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, Nat.succ_pos _, rfl⟩
    · obtain ⟨b, hb, e⟩ := nth_mem d h
      exact ⟨b + 1, Nat.succ_lt_succ hb, e⟩

/-- **The premise of step REP74**: each normal tight table for six fields is one of the six. -/
theorem complete : Absent.Complete six 6 := fun ws T N => by
  obtain ⟨sols, h, hl, _, _⟩ := REP62Small.finds_iff found_six
  have hs : ∀ F : List Nat → Prop, Search.Tight (List.range 6) F → Search.Normal (List.range 6) F →
      ∃ s ∈ sols, ∀ w, F w ↔ w ∈ S₆.words ∧ Search.Holds S₆ s w := fun F T N =>
    (Search.search_exact good₆ (Search.nodup_range 6) h F).mp ⟨T, N⟩
  obtain ⟨m, ml, mn, hm⟩ := partners (l := six) (r := sols)
    (R := fun t s => ∀ w, w ∈ tails t ↔ w ∈ S₆.words ∧ Search.Holds S₆ s w)
    (fun t ht => hs _ (tight_words.mp (six_tight t ht).1).1 (six_tight t ht).2)
    (six_apart.1.imp fun no s h h' => no fun w hw => (h' w).mpr ((h w).mp hw))
  obtain ⟨s, hs, e⟩ := hs _ (tight_words.mp T).1 N
  -- Six different partners are all there are.
  have hsm : s ∈ m := Decidable.byContradiction fun no => by
    have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, mn⟩) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs
      · exact (hm x hx).1
    rw [List.length_cons, ml, hl] at this
    exact absurd this (by decide)
  obtain ⟨_, t, ht, e'⟩ := hm s hsm
  obtain ⟨b, hb, rfl⟩ := nth_mem (.leaf []) ht
  exact ⟨b, hb, fun i => (e _).mpr ((e' _).mp (List.contains_iff_mem.mp (Absent.Tree.all_at (six_apart.2 _ ht) i)))⟩

/-! ## One table -/

section Table

variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α}

/-- The extra list of a table with one tail too many, when it isn't one of the tails: what step REP74 calls a surplus. -/
theorem to_absent {w : List α} (h : OneMore ws xs) (hn : ws.Nodup)
    (hx : xs.Nodup) (ho : w ∉ ws) (hp : ∀ m ∈ xs, (ws.map (without m)).Perm (without m w :: Extra.targets xs m)) :
    Surplus ws w xs where
  empty := h.passes.1
  distinct := hn
  nodup := h.nodup
  over := h.over
  absent := ho
  quota m hm u hu hs := by
    have e : (ws.filter fun v => decide (without m v = u)).length = (ws.map (without m)).count u := by
      rw [List.count, List.countP_map, List.countP_eq_length_filter]
      exact congrArg List.length (List.filter_congr fun v _ => Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans beq_iff_eq.symm))
    have one : (Extra.targets xs m).count u = 1 :=
      Nat.le_antisymm (List.nodup_iff_count.mp (Extra.targets_nodup hx m) u)
        (List.count_pos_iff.mpr (Extra.mem_targets.mpr ⟨hu, hs⟩))
    rw [e, (hp m hm).count_eq, List.count_cons, one]
    by_cases c : u = without m w
    · rw [ite_eq_left c, ite_eq_left (beq_iff_eq.mpr c.symm)]
    · rw [ite_eq_right c, ite_eq_right fun h => c (beq_iff_eq.mp h).symm]

/-- **1,958 tails aren't enough for seven fields.** -/
theorem two_more (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : Passes ws (wanted xs) xs) :
    1959 ≤ ws.length := by
  have least := REP78Seven.one_more hx h
  rw [h₇, REP78Seven.bound_seven] at least
  refine Nat.lt_of_le_of_ne least fun e => ?_
  have hv := clean_oneMore h (by rw [h₇, REP62Six.low_seven]; exact e.symm)
  have h₄ : 4 ≤ xs.length := h₇ ▸ by decide
  obtain ⟨two, hn⟩ := hv.two_cases hx h₄ fun _ => REP78Seven.none hx (Nat.le_of_eq h₇.symm)
  have hp := (hv.extra_only hx h₄ _).mpr rfl
  have he : extra (ws.map (clean xs)) xs = [] := two.elim (fun ho => Absent.absent_nil complete REP74.plan_ok
    REP74.cases_ok hx h₇ all (hv.extra_without hx h₄).2.1 (to_absent hv hn hx ho hp)) id
  exact REP72Seven.no_empty_surplus hx (Nat.le_of_eq h₇.symm) hn ⟨hv.nodup, hv.over, fun m hm => he ▸ hp m hm⟩

end Table

/-! ## All places -/

section Orders

variable {c : Ty} {F : List (Order c)}

/-- What is known of the size of a table for `k` fields that are left, for seven fields in all. -/
def bound (k : Nat) : Nat := if k = 7 then 1959 else low k

theorem total_seven : total bound 7 = 6398 := by decide +kernel

/-- **Seven fields need at least 6,398 orders**, of whatever kind. -/
theorem seven_lower (h : (Leaf.all c).length = 7) (hd : Decides F) : 6398 ≤ F.length := by
  have := least_by (t := bound) (fun ws xs hx hp => ?_) hd
  · rwa [h, total_seven] at this
  · unfold bound
    by_cases e : xs.length = 7
    · rw [ite_eq_left e]
      -- Seven different fields of seven are all.
      refine two_more hx e (fun x => Decidable.byContradiction fun no => ?_) hp
      have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, hx⟩) fun y _ => y.mem_all
      rw [List.length_cons, e, h] at this
      exact absurd this (by decide)
    · rw [ite_eq_right e]
      exact hp.length hx

/-- Orders that say the same count once, whatever list `G` has them all. -/
theorem nothing_gained {G : List (Order c)} (h : (Leaf.all c).length = 7) (hG : ∀ o ∈ F, tidy o ∈ G.map tidy)
    (hd : Decides F) : 6398 ≤ G.length :=
  seven_lower h (REP78Seven.decides_same hG hd)

end Orders

/-! ## Controls -/

/-- **Four fields have tables of both kinds** with 17 tails, where 16 are the least: the extra list isn't there, or it is
the empty tail. -/
theorem both_kinds : low 4 = 16 ∧
    (∃ ws : List (List (Fin 4)), OneMore ws (digits 4) ∧ extra ws (digits 4) ∉ ws ∧ extra ws (digits 4) ≠ []) ∧
    ∃ ws : List (List (Fin 4)), OneMore ws (digits 4) ∧ ws.Nodup ∧ extra ws (digits 4) = [] :=
  ⟨by decide, ⟨_, REP71Extra.absent.1, REP71Extra.absent.2.1.symm ▸ REP71Extra.absent.2.2,
    fun h => nomatch REP71Extra.absent.2.1.symm.trans h⟩, _, REP71Extra.empty_only.1, REP71Extra.empty_only.2.2.1,
    REP71Extra.empty_only.2.1⟩

theorem mem_nth {β : Type} (d : β) : ∀ {l : List β} {b : Nat}, b < l.length → Absent.nth d l b ∈ l
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: _, _ + 1, h => List.mem_cons_of_mem _ (mem_nth d (Nat.lt_of_succ_lt_succ h))

/-- A list of tables isn't complete if no member has only words of the table `t`, which is tight and normal. -/
theorem not_complete {ts : List (Absent.Tree Absent.Word)} {t : Absent.Tree Absent.Word} (ht : t ∈ six)
    (h : (ts.all fun t' => !(tails t').all fun w => (tails t).contains w) = true) : ¬ Absent.Complete ts 6 := fun C => by
  obtain ⟨b, hb, e⟩ := C _ (six_tight t ht).1 (six_tight t ht).2
  have := List.all_eq_true.mp h _ (mem_nth (.leaf []) hb)
  rw [List.all_eq_true.mpr fun w hw => ?_] at this
  · cases this
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact List.contains_iff_mem.mpr (e i)

/-- **A missing table**: any five of the six aren't all. -/
theorem missing : ∀ b < 6, ¬ Absent.Complete (six.eraseIdx b) 6 := fun b hb => by
  have key : ∀ b < 6, ((six.eraseIdx b).all fun t' =>
      !(tails t').all fun w => (tails (Absent.nth (.leaf []) six b)).contains w) = true := by decide +kernel
  exact not_complete (mem_nth _ hb) (key b hb)

/-- The same tree with other words. -/
def Tree.map (f : Absent.Word → Absent.Word) : Absent.Tree Absent.Word → Absent.Tree Absent.Word
  | .leaf w => .leaf (f w)
  | .two l r => .two (map f l) (map f r)

/-- The letters `0` and `1` change places. -/
def change (x : Nat) : Nat := if x = 0 then 1 else if x = 1 then 0 else x

/-- What is checked: the table with other letters is tight and not normal, and no table of the list has only words of `t`. -/
def exchanged (t : Absent.Tree Absent.Word) (ts : List (Absent.Tree Absent.Word)) : Bool :=
  let v := Tree.map (List.map change) t
  (quick (tails v) (List.range 6) && decide ((tails v).length ≤ low 6)) && decide (¬ Runs (tails v) (List.range 6)) &&
    (v :: ts).all fun t' => !(tails t').all fun w => (tails t).contains w

/-- **A wrong permutation**: with two letters exchanged in the first table the six aren't all. The table is still tight. Its
pairs don't run along the letters. -/
theorem wrong_letters : ∃ t ts, six = t :: ts ∧ Tight (tails (Tree.map (List.map change) t)) (List.range 6) ∧
    ¬ Runs (tails (Tree.map (List.map change) t)) (List.range 6) ∧
    ¬ Absent.Complete (Tree.map (List.map change) t :: ts) 6 := by
  have facts : ∃ t ts, six = t :: ts ∧ exchanged t ts = true := ⟨_, _, rfl, by decide +kernel⟩
  obtain ⟨t, ts, e, facts⟩ := facts
  obtain ⟨facts, h₃⟩ := Bool.and_eq_true_iff.mp facts
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp facts
  exact ⟨t, ts, e, (tight_quick (Search.nodup_range 6) (by decide)).mpr h₁, of_decide_eq_true h₂,
    not_complete (e ▸ List.mem_cons_self) h₃⟩

/-- **Outside of the clients that are counted**: a client that tosses a coin of its own does the work of two orders. So a
count of any clients isn't bounded by a count of orders. -/
theorem outside {c : Ty} (o o' : Order c) (h : (order o.1 o.2).Nodup) (h' : (order o'.1 o'.2).Nodup)
    (hl : o.1.length + o.2.length = o'.1.length + o'.2.length) :
    ∃ (b : Ty) (t : Tm [.shared .bit, .shared c] b), ∀ (d : Tm [] c) (e e' : Tm [.shared c] .bit),
      Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) ↔
        SameOn d e e' (order o.1 o.2) ∧ SameOn d e e' (order o'.1 o'.2) := by
  have hn : (order o'.1 o'.2).length = (order o.1 o.2).length := by
    show (List.map _ _ ++ _ :: List.map _ _).length = (List.map _ _ ++ _ :: List.map _ _).length
    rw [List.length_append, List.length_append, List.length_cons, List.length_cons, List.length_map, List.length_map,
      List.length_map, List.length_map]
    omega
  obtain ⟨Q, hQ⟩ : ∃ Q : Adaptive.Chooser c (order o.1 o.2).length, ∀ d e e', Adaptive.SameBy d e e' Q ↔
      SameOn d e e' (order o'.1 o'.2) := hn ▸ ⟨Adaptive.Plan.fixed _ [] (fun _ _ => List.not_mem_nil) h', fun _ _ _ =>
    forall_congr' fun _ => Adaptive.Plan.fixed_same h'⟩
  exact ⟨_, _, fun d e e' => (Adaptive.two_clients 0 (Adaptive.Plan.fixed _ [] (fun _ _ => List.not_mem_nil) h) Q).trans
    (and_congr (forall_congr' fun _ => Adaptive.Plan.fixed_same h) (hQ d e e'))⟩

/-! ## Axioms -/


/-- info: 'Cleap.Tests.REP89Join.complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms complete
/-- info: 'Cleap.Tests.REP89Join.seven_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven_lower
/-- info: 'Cleap.Tests.REP89Join.nothing_gained' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nothing_gained

/-- info: 'Cleap.Tests.REP89Join.missing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms missing
/-- info: 'Cleap.Tests.REP89Join.wrong_letters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wrong_letters
/-- info: 'Cleap.Tests.REP89Join.outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms outside

end Cleap.Tests.REP89Join
