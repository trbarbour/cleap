import Cleap.Bridge.REP96Exact
import Cleap.Bridge.REP101Routes

/-!
# Cleap.Bridge.REP108Agree: `justified` and `exact`, from one step to the other (step REP108, an experiment)

doc/TASK-LEAN-AFTER-1017.md, "REP108"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP108.md. Two clients count for a
generated query. The one of step REP96 takes every text that the reader accepts and any fuel, and has three answers. The one of
step REP91 takes fewer texts, a world from its caller and a positive fuel, and says `exact` or not.

* `books`: the assignments of the answers, of the cut paths and of the waiting paths are no more than those of the world.
* **`justified_iff`**: for a generated query, at any fuel and budget, REP96's client says `justified` exactly if nothing waits and
  no match was cut. So the first of its two tests, that the counts add up to the world, finds nothing more there.
* **`justified_fueled`**: from fuel 1 on, that is `exact` alone. `never_explored`: the second answer comes at fuel 0 only.
* `worldOf_joined`: on the common fragment the two typed worlds are one list. **`countQuery_iff`**: when REP91's client accepts,
  and what it then says.
* **`accepted`**: if it accepts, then `exact` and `justified` are the same, and so are the numbers.
* **`exact_iff`**: REP91's client gives an exact count if and only if REP96's is justified, the text is in the common fragment,
  and the list of unknowns is the right one. The last two are what the converse needs.
* `no_setting`: a run that says `exact` without a cut, and has a wrong number, shows that the program, the world and the text
  don't belong together.

**No command, rule or table reads this module**, and both clients stay as they are.
-/

namespace Cleap.REP108

open KicsLean Cleap.REP24 Cleap.REP31 Cleap.REP35 Cleap.REP51 Cleap.REP59 Cleap.REP69 Cleap.REP96
open Cleap.REP76 (Follows reads ways)
open Cleap.REP37 (val val_coherent widen linked_widen share_widen)
open Cleap.REP77 (audit audit_iff)
open Cleap.REP91 (Typed bits joined countQuery Refusal opened_draws joined_some)
open Cleap.REP101 (joined_reads)

/-- The library's reference bits. -/
abbrev Ref := KicsLean.Bool.L

/-! ## The books of a search -/

/-- The answers of the two values are all answers. -/
theorem shares_two (W : REP51.World) (g : Answer Ref → Bool) (l : List (Answer Ref)) :
    REP51.shares W (occurrences g true l) + REP51.shares W (occurrences g false l) = mass W (l.map Answer.map) := by
  rw [← REP59.shares_mass]
  unfold REP51.shares occurrences
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases g a <;> simp only [decide_true, reduceCtorEq, decide_false, ite_true, Bool.false_eq_true, ite_false, List.map_cons,
      List.sum_cons] <;> omega

/-- **No assignment is in two places**: with the answers, the cut paths and the waiting paths there are at most as many as in the
world. A failure is in none of them. -/
theorem books {W : REP51.World} {t : Ref} (hT : REP59.Typed W t) (g : Answer Ref → Bool) (k : Nat) :
    REP51.shares W (occurrences g true (round t k).1.answers) + REP51.shares W (occurrences g false (round t k).1.answers) +
      mass W (round t k).1.cut + mass W (round t k).2 ≤ REP51.size W [] := by
  have hn : ∀ D ∈ everywhere (round t k), ∃ d, D ∈ levels t d := round_nodes t k
  have h : mass W (everywhere (round t k)) ≤ REP51.size W [] := by
    rw [mass_swap hT hn, size_all hT.nodup]
    refine Nat.le_trans (sum_le (g := fun _ => 1) fun x _ => at_most_one t k (val (assign x))) (Nat.le_of_eq ?_)
    induction REP41.all (record W) with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]
  unfold everywhere Account.maps at h
  simp only [REP59.mass_append] at h
  rw [shares_two]
  omega

/-! ## When a judgement is `justified` -/

section Judge

variable {W : REP51.World} {g : Answer Ref → Bool} {P : Refining Ref} {text : Bool → Nat} (S : Setting W g P text)
  (n budget : Nat)

/-- Whatever the answer, its numbers are those of the raw client. -/
theorem judge_low : (judge S n budget).low = (count W g P.run n budget).low := by
  unfold judge
  dsimp only
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- **`justified` in general**: the counts add up to the world, or nothing waits and no match was cut. -/
theorem judge_iff : (judge S n budget).known = .justified ↔
    (count W g P.run n budget).low true + (count W g P.run n budget).low false = REP51.size W [] ∨
      (count W g P.run n budget).exact = true ∧ (count W g P.run n budget).reply.flags.narrowingCut = false := by
  unfold judge
  dsimp only
  split
  · next h => exact ⟨fun _ => .inl h, fun _ => rfl⟩
  · next h =>
    split
    · next he =>
      split
      · next hc => exact ⟨fun _ => .inr ⟨he, hc⟩, fun _ => rfl⟩
      · next hc => exact ⟨fun h' => (nomatch h'), fun h' => h'.elim (absurd · h) fun h' => absurd h'.2 hc⟩
    · next he => exact ⟨fun h' => (nomatch h'), fun h' => h'.elim (absurd · h) fun h' => absurd h'.1 he⟩

include S in
/-- **Full counts leave nothing over**: no path waits that stands for an assignment, and none was cut. -/
theorem full_empty (h : (count W g P.run n budget).low true + (count W g P.run n budget).low false = REP51.size W []) :
    (count W g P.run n budget).exact = true ∧
      mass W (round (P.run n Supply.root) (count W g P.run n budget).reply.nodes).1.cut = 0 := by
  obtain ⟨k, _, hr, hk, hw, _⟩ := count_spec W g P.run n budget
  have hb := books (S.typed n) g k
  have hl : ∀ v, (count W g P.run n budget).low v =
      REP51.shares W (occurrences g v (round (P.run n Supply.root) k).1.answers) := fun v => by
    show REP51.shares W (occurrences g v (count W g P.run n budget).reply.answers) = _
    rw [hr, (searchAt_round P.run n k).1]
    unfold REP51.shares occurrences
    rw [List.filter_reverse, List.map_reverse, List.sum_reverse]
  rw [hl, hl] at h
  have hw : (count W g P.run n budget).wait = mass W (round (P.run n Supply.root) k).2 := hw
  rw [hk]
  unfold Count.exact
  exact ⟨beq_iff_eq.mpr (by omega), by omega⟩

include S in
/-- **A run can refute a setting.** If it says `exact`, no match was cut, and a number is wrong, then the program, the world and
the text don't belong together. -/
theorem clean_run (he : (count W g P.run n budget).exact = true)
    (hc : (count W g P.run n budget).reply.flags.narrowingCut = false) (v : Bool) : (count W g P.run n budget).low v = text v :=
  judge_low S n budget ▸ Judged.low_justified _ (judge_justified S he hc) v

end Judge

/-- The same as a refutation. -/
theorem no_setting {W : REP51.World} {g : Answer Ref → Bool} {P : Refining Ref} {text : Bool → Nat} {n budget : Nat}
    (he : (count W g P.run n budget).exact = true) (hc : (count W g P.run n budget).reply.flags.narrowingCut = false) {v : Bool}
    (hv : (count W g P.run n budget).low v ≠ text v) : ¬ Setting W g P text := fun S => hv (clean_run S n budget he hc v)

/-! ## A generated query, at every fuel -/

section Query

variable {q : Program _root_.Bool.L} {o : Option (Raw 0)}

/-- **Every path of a text stands for an assignment**, since each draw has an alternative. -/
theorem path_size (r : Raw 0) (n : Nat) {d : Nat} {D : DecisionMap} (hD : D ∈ levels (r.run n Supply.root) d) :
    0 < REP51.size (world r) D := by
  have hl := run_linked r n hD
  have h := share_nest (draws_nodup r) (linked_widen hl)
  rw [share_widen _ hl, draws_world] at h
  unfold world
  rw [← h]
  exact share_pos D (r.label.world_pos)

/-- The generator's substitution keeps the world. -/
theorem world_given (r : Raw 0) : world r = world r.given := by
  unfold world draws Raw.label
  rw [show (r.given.alloc 0).1.draws = _ from (r.known_alloc _ 0).1]

/-- **`justified` for a generated query**, at any fuel, zero included, and any budget: nothing waits and no match was cut. -/
theorem justified_iff (h : Follows q o) (hS : reads o = true) (n budget : Nat) :
    (judgeQuery h hS n budget).known = .justified ↔
      (count (worldOf o) bit (REP96.refer q) n budget).exact = true ∧
        (count (worldOf o) bit (REP96.refer q) n budget).reply.flags.narrowingCut = false := by
  refine (judge_iff (setting h hS) n budget).trans ⟨fun hj => hj.elim (fun hf => ?_) id, .inr⟩
  obtain ⟨he, hm⟩ := full_empty (setting h hS) n budget hf
  refine ⟨he, ?_⟩
  obtain ⟨k, _, hr, hk, _⟩ := count_spec (worldOf o) bit (refined h).run n budget
  rw [hk] at hm
  show (count (worldOf o) bit (refined h).run n budget).reply.flags.narrowingCut = false
  rw [hr, (searchAt_round _ n k).2.1]
  cases hc : (round ((refined h).run n Supply.root) k).1.cut with
  | nil => rfl
  | cons D l =>
    obtain ⟨d, hD⟩ := round_nodes ((refined h).run n Supply.root) k D (by
      unfold everywhere Account.maps
      rw [hc]; simp only [List.mem_append, List.mem_cons, true_or, or_true])
    have hz := REP59.mass_zero.mp hm D (hc ▸ List.mem_cons_self)
    obtain ⟨r, rfl, hq⟩ := h
    have hrun : REP96.refer q = r.given.run := funext fun n => funext fun s => hq n s
    have hD : D ∈ levels (REP96.refer q n Supply.root) d := hD
    rw [hrun] at hD
    rw [show worldOf (some r) = world r.given from world_given r] at hz
    exact absurd hz (Nat.ne_of_gt (path_size r.given n hD))

/-- The query started at the place `s`. The clients always start at the root, so this program drops the place that it gets. -/
def startedAt (h : Follows q o) (s : Supply) : Refining Ref where
  run n _ := REP96.refer q n s
  refines _ hn := (refined h).refines s hn

/-- From fuel 1 on no match is cut. -/
theorem no_cut (h : Follows q o) (W : REP51.World) (n budget : Nat) :
    (count W bit (REP96.refer q) (n + 1) budget).reply.flags.narrowingCut = false := by
  obtain ⟨k, _, hr, _⟩ := count_spec W bit (REP96.refer q) (n + 1) budget
  obtain ⟨r, rfl, hq⟩ := h
  have hrun : REP96.refer q = r.given.run := funext fun n => funext fun s => hq n s
  rw [hr]
  refine Whole.search (P := REP96.refer q) ?_ k
  rw [hrun, Raw.run_eq]; exact lift_whole _ n _ fun x => x.elim0

/-- **From fuel 1 on, `justified` is `exact`.** -/
theorem justified_fueled (h : Follows q o) (hS : reads o = true) (n budget : Nat) :
    (judgeQuery h hS (n + 1) budget).known = .justified ↔ (count (worldOf o) bit (REP96.refer q) (n + 1) budget).exact = true :=
  (justified_iff h hS (n + 1) budget).trans ⟨And.left, fun he => ⟨he, no_cut h _ n budget⟩⟩

/-- **The second answer comes at fuel 0 only.** -/
theorem never_explored (h : Follows q o) (hS : reads o = true) (n budget : Nat) :
    (judgeQuery h hS (n + 1) budget).known ≠ .explored := by
  have hc := no_cut h (worldOf o) n budget
  unfold judgeQuery judge
  dsimp only
  split
  · exact fun h => nomatch h
  · split
    · split
      · exact fun h => nomatch h
      · next h' => exact absurd hc h'
    · exact fun h => nomatch h

/-! ## The common fragment -/

variable {p : Typed} {W : REP51.World} {n budget : Nat} {c : Count}

theorem bits_world : ∀ n k, REP77.world k (bits n) = (List.range' k n).map fun j => ([j], bitTy)
  | 0, _ => rfl
  | n + 1, k => congrArg (([k], bitTy) :: ·) (bits_world n (k + 1))

/-- **World transport**: the two steps have the same typed world, name by name. -/
theorem worldOf_joined (hp : joined o = some p) : worldOf o = REP77.world 0 (bits p.1) := by
  obtain ⟨r, rfl, hr⟩ := joined_some hp
  obtain ⟨j, hj, hd⟩ := opened_draws _ hr
  refine (world_given r).trans ?_
  unfold world draws Raw.label
  rw [show (r.given.alloc 0).1.draws = _ from hd, bits_world, hj, Nat.zero_add]
  unfold nest widen
  simp only [List.map_map]
  rfl

/-- **When REP91's client accepts, and what it says then**: the text is in the common fragment, the list is the text's own world,
and the count is the raw one. No agreement of the program with the text is needed, and none is checked. -/
theorem countQuery_iff : countQuery q o W n budget = .ok c ↔
    (joined o).isSome = true ∧ W = worldOf o ∧ c = count (worldOf o) bit (REP96.refer q) (n + 1) budget := by
  unfold countQuery
  cases hp : joined o with
  | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | some p =>
    dsimp only
    rw [worldOf_joined hp]
    cases ha : audit p.2 W with
    | some f => exact ⟨fun h => (nomatch h), fun h => by rw [(audit_iff p.2 W).mpr h.2.1] at ha; cases ha⟩
    | none =>
      cases (audit_iff p.2 W).mp ha
      exact ⟨fun h => ⟨rfl, rfl, (Except.ok.inj h).symm⟩, fun h => congrArg Except.ok h.2.2.symm⟩

/-- **If REP91's client accepts, the two agree**: `exact` is `justified`, and the numbers are the same, exact or not. The
premise `hS` is the reader's check of step REP76. In the common fragment it always holds, by `joined_reads`. -/
theorem accepted (h : Follows q o) (hS : reads o = true) (hc : countQuery q o W n budget = .ok c) :
    ((judgeQuery h hS (n + 1) budget).known = .justified ↔ c.exact = true) ∧ (judgeQuery h hS (n + 1) budget).low = c.low := by
  obtain ⟨-, -, rfl⟩ := countQuery_iff.mp hc
  exact ⟨justified_fueled h hS n budget, judge_low _ _ _⟩

/-- **Not exact is the first answer**, with the same number of waiting assignments. -/
theorem accepted_bounds (h : Follows q o) (hS : reads o = true) (hc : countQuery q o W n budget = .ok c) :
    (judgeQuery h hS (n + 1) budget).known = .bounds ↔ c.exact = false := by
  have ha := (accepted h hS hc).1
  have he := never_explored h hS n budget
  cases hk : (judgeQuery h hS (n + 1) budget).known with
  | bounds => exact ⟨fun _ => Bool.eq_false_iff.mpr fun hx => (nomatch hk.symm.trans (ha.mpr hx)), fun _ => rfl⟩
  | explored => exact absurd hk he
  | justified => exact ⟨fun h => (nomatch h), fun hx => (nomatch (ha.mp hk).symm.trans hx)⟩

/-- **Both directions.** An exact count of REP91's client is a justified one of REP96's, and what the way back needs besides: the
text is in the common fragment, and the caller's list is the text's world. -/
theorem exact_iff (h : Follows q o) (hS : reads o = true) :
    (∃ c, countQuery q o W n budget = .ok c ∧ c.exact = true) ↔
      (judgeQuery h hS (n + 1) budget).known = .justified ∧ (joined o).isSome = true ∧ W = worldOf o := by
  constructor
  · rintro ⟨c, hc, he⟩
    exact ⟨(accepted h hS hc).1.mpr he, (countQuery_iff.mp hc).1, (countQuery_iff.mp hc).2.1⟩
  · rintro ⟨hj, hp, hW⟩
    exact ⟨_, countQuery_iff.mpr ⟨hp, hW, rfl⟩, (justified_fueled h hS n budget).mp hj⟩

/-- **REP91's theorem from REP96's**: an accepted and exact count is that of the text, by the judgement, and without a count of
the translated text. -/
theorem exact_justified (h : Follows q o) (hc : countQuery q o W n budget = .ok c) (he : c.exact = true) (v : Bool) :
    c.low v = ways o v := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (countQuery_iff.mp hc).1
  have ha := accepted h (joined_reads hp) hc
  rw [← ha.2]
  exact Judged.low_justified _ (ha.1.mpr he) v

end Query

end Cleap.REP108
