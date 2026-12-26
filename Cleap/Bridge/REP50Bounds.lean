import Cleap.Bridge.REP35Fresh
import Cleap.Bridge.REP36Budget

/-!
# Cleap.Bridge.REP50Bounds: a count between two bounds when the node budget runs out (step REP50, an experiment)

doc/TASK-LEAN-AFTER-726.md, "REP50"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP50.md. If the node budget sufficed, the
shares of the answers `v` are the number of ways to `v` (step REP31). Here the budget may run out.

REP24's `round` is the runtime's search with a full account (`searchAt_round`): it keeps the paths that still wait, which the
runtime's reply forgets. The **lower bound** is the sum of the shares of the answers `v`. The **upper bound** adds the shares of
the waiting paths (`waiting`), because all of their ways might give `v`.

* **`Src.ways_between`, `Raw.ways_between`**: the ways of the source lie between the bounds, at every budget.
* **`round_succ`**: one more node of budget is one more step. **`nested`**: so a larger budget never widens the bounds.
* `mass_kids`, `split_same`: a guard can make them narrower, and a plain choice never does.
* **`closed_iff`**: they meet exactly if the budget wasn't exceeded. `Src.between_exact`: so they do from REP36's bound on.
* **`between_reply`**: bounds from the reply alone. The upper one is what the other answers leave of the world. It is right, and
  never better.

All of this is about one round, at one fuel. Bounds of several rounds must not be added. **No command, rule or table reads this
module.**
-/

namespace Cleap.REP50

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP31

/-! ## The definitions -/

/-- Two bounds, both included. -/
structure Between where
  low : Nat
  high : Nat
deriving DecidableEq, Repr

/-- `b` lies inside `a`. -/
def Between.Within (b a : Between) : Prop := a.low ≤ b.low ∧ b.high ≤ a.high

/-- The shares of a list of paths together. -/
def mass (W : World) (l : List DecisionMap) : Nat := (l.map (share W)).sum

theorem mass_append (W : World) (l l' : List DecisionMap) : mass W (l ++ l') = mass W l + mass W l' := by
  unfold mass; rw [List.map_append, List.sum_append]

theorem mass_perm {W : World} {l l' : List DecisionMap} (h : l.Perm l') : mass W l = mass W l' := (h.map _).sum_nat

section Tree

variable {α β : Type} [Normalize α] [DecidableEq β]

/-- The assignments of the paths that wait when the budget is spent. -/
def waiting (W : World) (t : α) (budget : Nat) : Nat := mass W (round t budget).2

/-- **The bounds for the value `v`**, from one traversal. -/
def between (W : World) (g : Answer α → β) (t : α) (budget : Nat) (v : β) : Between :=
  let r := round t budget
  let l := shares W (occurrences g v r.1.answers)
  ⟨l, l + mass W r.2⟩

/-- **Bounds from the runtime's reply**, without the waiting paths: if the budget was exceeded, everything that the answers with
another value leave of the world. -/
def replied (W : World) (g : Answer α → β) (r : Result α) (v : β) : Between :=
  let l := shares W (occurrences g v r.answers)
  ⟨l, if r.flags.budgetCut then size W - shares W (r.answers.filter fun a => !decide (g a = v)) else l⟩

/-! ## One more node -/

/-- One step of the search on its account. -/
def next (t : α) : Account α × List DecisionMap → Account α × List DecisionMap
  | (l, []) => (l, [])
  | (l, D :: rest) => (l.file D (Normalize.probe D t), rest ++ kids t D)

theorem tour_succ (t : α) : ∀ (b : Nat) (front back : List DecisionMap) (l : Account α),
    tour t (b + 1) front back l = next t (tour t b front back l)
  | 0, D :: front, back, l => by
    show (_, front ++ ((kids t D).reverse ++ back).reverse) = (_, (front ++ back.reverse) ++ kids t D)
    rw [List.reverse_append, List.reverse_reverse, List.append_assoc]
  | 0, [], back, l => by
    show (match back.reverse with
      | [] => (l, [])
      | D :: front => tour t 0 front (kids t D).reverse (l.file D (Normalize.probe D t))) = next t (l, back.reverse)
    cases back.reverse with
    | nil => rfl
    | cons D front =>
      show (_, front ++ (kids t D).reverse.reverse) = (_, front ++ kids t D)
      rw [List.reverse_reverse]
  | b + 1, D :: front, back, l => tour_succ t b _ _ _
  | b + 1, [], back, l => by
    rw [tour, tour]
    cases back.reverse with
    | nil => rfl
    | cons D front => exact tour_succ t b _ _ _

/-- **A budget of one node more does one step more.** -/
theorem round_succ (t : α) (b : Nat) : round t (b + 1) = next t (round t b) := tour_succ t b _ _ _

/-! ## The bounds hold -/

variable [NonDet α] [Semantics α β] [Simulates α β] [OpenSteps α] {W : World} (hW : (W.map Prod.fst).Nodup)
  (hp : ∀ e ∈ W, 0 < e.2) {t : α} (hG : Simulates.Good [] t) (hL : LinkedTree W t)

omit [OpenSteps α] [DecidableEq β] in
include hW hp hG hL in
theorem mass_parts (budget : Nat) {l : List DecisionMap} (h : ∀ D ∈ l, D ∈ everywhere (round t budget)) :
    parts W always l = mass W l :=
  congrArg List.sum (List.map_congr_left fun D hD =>
    (part_always W D).trans (round_region (β := β) hW hp hG hL budget D (h D hD)))

omit [OpenSteps α] [DecidableEq β] [NonDet α] [Semantics α β] [Simulates α β] in
theorem in_answers {budget : Nat} {l : List (Answer α)} (h : ∀ a ∈ l, a ∈ (round t budget).1.answers) :
    ∀ D ∈ l.map Answer.map, D ∈ everywhere (round t budget) := fun D hD => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hD
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (h a ha)))

omit [Normalize α] [DecidableEq β] [NonDet α] [Semantics α β] [Simulates α β] [OpenSteps α] in
theorem shares_mass (l : List (Answer α)) : shares W l = mass W (l.map Answer.map) := by
  unfold shares mass; rw [List.map_map]; rfl

include hW hp hG hL in
/-- **The assignments with the value `v` lie between the bounds**, whatever the budget. Guards are allowed. -/
theorem valued_between (budget : Nat) {g : Answer α → β} (hg : Reads g (round t budget).1.answers) (v : β) :
    (between W g t budget v).low ≤ valued W t v ∧ valued W t v ≤ (between W g t budget v).high := by
  have h := bounds_guarded (W := W) always hG budget hg v
  rw [valuedIf_always] at h
  unfold partsOf at h
  rw [mass_parts (β := β) hW hp hG hL budget (in_answers (l := occurrences g v _) fun a ha => (List.mem_filter.mp ha).1),
    mass_parts (β := β) hW hp hG hL budget fun D hD => List.mem_append_right _ hD, ← shares_mass] at h
  exact h

/-! ## More budget never widens them -/

omit [DecidableEq β] [OpenSteps α] in
include hW hp hG hL in
/-- The shares of a node and of its children, assignment by assignment. -/
theorem share_swap {D : DecisionMap} {d : Nat} (hD : D ∈ levels t d) :
    share W D = ((all W).map fun ρ => (satB ρ.val D).toNat).sum ∧
    mass W (kids t D) = ((all W).map fun ρ => (kids t D).countP (satB ρ.val)).sum := by
  have regions : ∀ {E : DecisionMap} {e : Nat}, E ∈ levels t e → share W E = region W E := fun hE =>
    (region_share hW hp (levels_wellScoped (β := β) hG ⟨_, hE⟩) (hL _ _ hE)).symm
  refine ⟨(regions hD).trans (countP_sum _ _), ?_⟩
  exact (congrArg List.sum (List.map_congr_left fun E hE =>
    regions (e := d + 1) (List.mem_flatMap.mpr ⟨D, hD, hE⟩))).trans
      (count_swap (fun (ρ : Total W) E => satB ρ.val E) (all W) (kids t D))

omit [DecidableEq β] in
include hW hp hG hL in
/-- **The children of a node have no more ways than the node.** They have fewer if a guard refuses some. -/
theorem mass_kids {D : DecisionMap} {d : Nat} (hD : D ∈ levels t d) : mass W (kids t D) ≤ share W D := by
  obtain ⟨h₁, h₂⟩ := share_swap (β := β) hW hp hG hL hD
  rw [h₁, h₂]
  refine sum_le fun ρ _ => ?_
  have one : (kids t D).countP (satB ρ.val) ≤ 1 :=
    countP_le_one ((kids_forks t D).imp fun h h₁ h₂ => h.apart ((satB_iff _ _).mp h₁) ((satB_iff _ _).mp h₂))
  rcases Nat.eq_zero_or_pos ((kids t D).countP (satB ρ.val)) with h | h
  · rw [h]; exact Nat.zero_le _
  · obtain ⟨E, hE, hs⟩ := List.countP_pos_iff.mp h
    have : satB ρ.val D = true :=
      (satB_iff _ _).mpr fun e he => (satB_iff _ _).mp hs e ((kids_suffix hE).subset he)
    rw [this]; exact one

omit [DecidableEq β] [OpenSteps α] in
include hW hp hG hL in
/-- **A plain choice changes nothing**: the alternatives have the share of the node together. So neither bound moves. -/
theorem split_same {D : DecisionMap} {d : Nat} (hD : D ∈ levels t d) (ha : Asks W (Normalize.probe D t))
    (he : ¬ Ends (Normalize.probe D t)) : mass W (kids t D) = share W D := by
  obtain ⟨h₁, h₂⟩ := share_swap (β := β) hW hp hG hL hD
  rw [h₁, h₂]
  exact congrArg List.sum (List.map_congr_left fun ρ _ => kids_count hW ha he ρ)

include hW hp hG hL in
/-- One more node of budget: the lower bound doesn't fall, and the upper bound and the waiting ways don't rise. -/
theorem step_within (g : Answer α → β) (b : Nat) (v : β) :
    (between W g t (b + 1) v).Within (between W g t b v) ∧ waiting W t (b + 1) ≤ waiting W t b := by
  have hn := fun D (hD : D ∈ (round t b).2) => round_nodes t b D (List.mem_append_right _ hD)
  unfold between waiting Between.Within
  rw [round_succ]
  cases hr : (round t b).2 with
  | nil =>
    have : round t b = ((round t b).1, []) := Prod.ext rfl hr
    rw [this]
    exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, Nat.le_refl _⟩
  | cons D rest =>
    have e : round t b = ((round t b).1, D :: rest) := Prod.ext rfl hr
    obtain ⟨d, hd⟩ := hn D (by rw [hr]; exact List.mem_cons_self)
    have hk := mass_kids (β := β) hW hp hG hL hd
    rw [e]
    dsimp only [next]
    have hm : mass W (D :: rest) = share W D + mass W rest := rfl
    rw [mass_append, hm]
    cases hq : Normalize.probe D t with
    | value a =>
      rw [show kids t D = [] from kids_of_ends (by rw [hq]; trivial)]
      have hz : mass W [] = 0 := rfl
      rw [hz]
      show (shares W (occurrences g v _) ≤ shares W (occurrences g v (⟨a, D⟩ :: _)) ∧ _) ∧ _
      by_cases h : g ⟨a, D⟩ = v
      · have : shares W (occurrences g v (⟨a, D⟩ :: (round t b).1.answers)) =
            share W D + shares W (occurrences g v (round t b).1.answers) := by
          unfold occurrences; rw [List.filter_cons_of_pos (p := fun a => decide (g a = v)) (decide_eq_true h)]; rfl
        dsimp only [Account.file]
        rw [this]; exact ⟨⟨by omega, by omega⟩, by omega⟩
      · have : occurrences g v (⟨a, D⟩ :: (round t b).1.answers) = occurrences g v (round t b).1.answers :=
          List.filter_cons_of_neg (p := fun a => decide (g a = v)) fun h' => h (of_decide_eq_true h')
        dsimp only [Account.file]
        rw [this]; exact ⟨⟨by omega, by omega⟩, by omega⟩
    | _ => exact ⟨⟨Nat.le_refl _, by dsimp only [Account.file]; omega⟩, by omega⟩

include hW hp hG hL in
/-- **A larger budget gives bounds inside the old ones.** So the last round is the best, and earlier ones add nothing. -/
theorem nested (g : Answer α → β) {b c : Nat} (h : b ≤ c) (v : β) :
    (between W g t c v).Within (between W g t b v) ∧ waiting W t c ≤ waiting W t b := by
  induction h with
  | refl => exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, Nat.le_refl _⟩
  | @step m _ ih =>
    have s := step_within hW hp hG hL g m v
    exact ⟨⟨Nat.le_trans ih.1.1 s.1.1, Nat.le_trans s.1.2 ih.1.2⟩, Nat.le_trans s.2 ih.2⟩

/-! ## When they meet -/

omit [Normalize α] [DecidableEq β] [NonDet α] [Semantics α β] [Simulates α β] [OpenSteps α] in
include hp in
theorem mass_zero {l : List DecisionMap} : mass W l = 0 ↔ l = [] := by
  cases l with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons D l =>
    have := share_pos D hp
    have e : mass W (D :: l) = share W D + mass W l := rfl
    exact ⟨fun h => by omega, fun h => nomatch h⟩

omit [NonDet α] [Semantics α β] [Simulates α β] [OpenSteps α] in
include hp in
/-- **The bounds meet exactly if no path waits**, for any value. -/
theorem closed_iff (g : Answer α → β) (budget : Nat) (v : β) :
    (between W g t budget v).low = (between W g t budget v).high ↔ (round t budget).2 = [] := by
  rw [← mass_zero hp]
  exact ⟨fun h => Nat.add_left_cancel (h.symm.trans (Nat.add_zero _).symm), fun h =>
    (Nat.add_zero _).symm.trans (congrArg (_ + ·) h.symm)⟩

/-! ## What the reply still knows -/

omit [Normalize α] [NonDet α] [Semantics α β] [Simulates α β] [OpenSteps α] in
theorem shares_split (g : Answer α → β) (v : β) : ∀ l : List (Answer α),
    shares W l = shares W (occurrences g v l) + shares W (l.filter fun a => !decide (g a = v))
  | [] => rfl
  | a :: l => by
    have ih := shares_split g v l
    have e : ∀ l', shares W (a :: l') = share W a.map + shares W l' := fun _ => rfl
    unfold occurrences at ih ⊢
    rw [e, ih, List.filter_cons, List.filter_cons]
    cases decide (g a = v) with
    | true => simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, e]; omega
    | false => simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, e]; omega

omit [DecidableEq β] in
include hW hp hG hL in
/-- Answers and waiting paths together have no more ways than the world. -/
theorem mass_size (budget : Nat) : shares W (round t budget).1.answers + waiting W t budget ≤ size W := by
  have h := parts_total W always t budget
  have hs : satisfying W always = size W := (congrFun List.countP_true _).trans (all_length W)
  rw [hs, mass_parts (β := β) hW hp hG hL budget fun _ h => h] at h
  unfold everywhere Account.maps at h
  rw [mass_append, mass_append, ← shares_mass] at h
  unfold waiting
  omega

include hW hp hG hL in
/-- **The reply's bounds contain those of the account**, and the lower ones are equal. -/
theorem between_reply {P : Program α} {n : Nat} (e : P n Supply.root = t) (g : Answer α → β) (budget : Nat) (v : β) :
    (replied W g (searchAt P n budget) v).low = (between W g t budget v).low ∧
    (between W g t budget v).high ≤ (replied W g (searchAt P n budget) v).high := by
  obtain ⟨h₁, _, h₃⟩ := searchAt_round P n budget
  rw [e] at h₁ h₃
  have rev : ∀ p : Answer α → Bool, shares W ((round t budget).1.answers.reverse.filter p) =
      shares W ((round t budget).1.answers.filter p) := fun p => by rw [List.filter_reverse, shares_reverse]
  unfold replied between occurrences
  dsimp only
  rw [h₁, h₃, rev, rev]
  refine ⟨rfl, ?_⟩
  cases hr : (round t budget).2 with
  | nil => exact Nat.le_refl _
  | cons D rest =>
    have hs := mass_size (β := β) hW hp hG hL budget
    rw [shares_split g v] at hs
    unfold waiting occurrences at hs
    rw [hr] at hs
    show _ ≤ size W - _
    omega

end Tree

/-! ## The bounds on the ways of a source program -/

end Cleap.REP50

namespace Cleap.REP31.Src

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP36 Cleap.REP50

/-- **The bounds on the ways of `p`** at the fuel `n`, from one traversal with a node budget. -/
def between (p : Src 0) (n budget : Nat) (v : Bool) : Between := REP50.between (p.world .top) bit (p.lift .top n nobody) budget v

section

variable {p : Src 0} (hF : p.Fresh)
include hF

/-- **The ways of the source lie between the bounds**, at every budget and every positive fuel. -/
theorem ways_between (hS : p.settled = true) (n budget : Nat) (v : Bool) :
    (p.between (n + 1) budget v).low ≤ p.ways v ∧ p.ways v ≤ (p.between (n + 1) budget v).high := by
  rw [ways_eq .top hF n v]
  exact valued_between (world_nodup hF) (world_pos _) (lift_good (n + 1) _ (fun x => x.elim0) []) (lift_linked_fresh hF (n + 1))
    budget (reads_of_settled (lift_settled hS (n + 1)) budget) v

/-- **A larger budget gives bounds inside the old ones.** The result may be unread. -/
theorem between_nested (n : Nat) {b c : Nat} (h : b ≤ c) (v : Bool) : (p.between n c v).Within (p.between n b v) :=
  (nested (world_nodup hF) (world_pos _) (lift_good n _ (fun x => x.elim0) []) (lift_linked_fresh hF n) bit h v).1

/-- **The reply's bounds are right too**, and never better. -/
theorem between_replied (n budget : Nat) (v : Bool) :
    (p.between n budget v).Within (replied (p.world .top) bit (searchAt p.run n budget) v) :=
  have h := between_reply (world_nodup hF) (world_pos _) (lift_good n _ (fun x => x.elim0) []) (lift_linked_fresh hF n)
    (P := p.run) rfl bit budget v
  ⟨Nat.le_of_eq h.1, h.2⟩

/-- **Enough budget gives the count**: from REP36's bound on, both bounds are the ways. -/
theorem between_exact (hS : p.settled = true) (n : Nat) {budget : Nat} (hb : nodes p ≤ budget) (v : Bool) :
    p.between (n + 1) budget v = ⟨p.ways v, p.ways v⟩ := by
  have hq := nodes_enough hF (n + 1) hb
  rw [(searchAt_round p.run (n + 1) budget).2.2] at hq
  have he : (round (p.lift .top (n + 1) nobody) budget).2 = [] := by
    cases hr : (round (p.lift .top (n + 1) nobody) budget).2 with
    | nil => rfl
    | cons D rest =>
      have : (round (p.run (n + 1) Supply.root) budget).2 = D :: rest := hr
      rw [this] at hq; cases hq
  have hc := (closed_iff (W := p.world .top) (world_pos p) bit budget v).mpr he
  have h := ways_between hF hS n budget v
  have hc : (p.between (n + 1) budget v).low = (p.between (n + 1) budget v).high := hc
  have ext : ∀ {a b : Between}, a.low = b.low → a.high = b.high → a = b := fun {a b} h h' => by
    cases a; cases b; cases h; cases h'; rfl
  exact ext (by dsimp only; omega) (by dsimp only; omega)

end

/-- **The bounds meet exactly if the runtime's reply says that the budget sufficed.** -/
theorem between_closed (p : Src 0) (n budget : Nat) (v : Bool) :
    (p.between n budget v).low = (p.between n budget v).high ↔ (searchAt p.run n budget).flags.budgetCut = false := by
  refine (closed_iff (W := p.world .top) (world_pos p) bit budget v).trans ?_
  rw [(searchAt_round p.run n budget).2.2]
  show _ = [] ↔ (!(round (p.lift .top n nobody) budget).2.isEmpty) = false
  cases (round (p.lift .top n nobody) budget).2 with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons => exact ⟨(fun h => nomatch h), fun h => nomatch h⟩

end Cleap.REP31.Src

namespace Cleap.REP35.Raw

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP50

/-- The bounds for a program without labels. -/
def between (r : Raw 0) (n budget : Nat) (v : Bool) : Between := r.label.between n budget v

/-- **For a program without labels, only the check on the source is left**: the ways lie between the bounds. -/
theorem ways_between {r : Raw 0} (hS : r.settled = true) (n budget : Nat) (v : Bool) :
    (r.between (n + 1) budget v).low ≤ r.ways v ∧ r.ways v ≤ (r.between (n + 1) budget v).high := by
  have e : erase r.label = r := r.erase_alloc 0
  have h := Src.ways_between (p := r.label) (r.alloc_fresh 0) (by rw [← settled_erase, e]; exact hS) n budget v
  rwa [← ways_erase, e] at h

theorem between_nested (r : Raw 0) (n : Nat) {b c : Nat} (h : b ≤ c) (v : Bool) :
    (r.between n c v).Within (r.between n b v) := Src.between_nested (r.alloc_fresh 0) n h v

end Cleap.REP35.Raw
