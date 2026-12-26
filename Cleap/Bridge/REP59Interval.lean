import Cleap.Bridge.REP50Bounds
import Cleap.Bridge.REP51Search

/-!
# Cleap.Bridge.REP59Interval: bounds on a count for unknowns of nested types (step REP59, an experiment)

doc/TASK-LEAN-AFTER-754.md, "REP59"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP59.md. Step REP50 bounds a count of bits
when the node budget runs out. Step REP51 counts for unknowns of nested finite types, if the budget suffices. This module joins
them. A type may be empty here, and then a path can wait that stands for nothing.

* `Typed W t`: the premises about a term. `Typed.of_within` gets them from step REP51's `Within`.
* **`valued_between`**: the assignments under which the term means `v` lie between the bounds, at every budget.
  `source_between` says it of a list of source values, with an explicit decoding.
* **`nested`**: a larger budget never widens the bounds.
* **`meet_iff`, `waiting_zero`**: the bounds meet exactly if every waiting path stands for no assignment. **`meet_exact`**: then
  they are the count, at this budget and every larger one, although the reply may say that the budget was exceeded.
* **`meet_iff_reply`**: if every type inside the world has a value, they meet exactly if the budget wasn't exceeded.
* **`measured`**: one traversal that returns the runtime's reply and the bounds. `measured_reply`: the reply is unchanged.

All of this is about one round, at one fuel. **No command, rule or table reads this module.**
-/

namespace Cleap.REP59

open KicsLean Cleap.REP24 Cleap.REP51
open Cleap.REP41 (Ty Val)
open Cleap.REP37 (val val_coherent)
open Cleap.REP50 (Between next round_succ)

/-! ## The definitions -/

/-- **The premises about a term**: the unknowns are listed once, the term is good, and each path of its search fits the types. -/
structure Typed (W : REP51.World) (t : Bool.L) : Prop where
  nodup : (W.map Prod.fst).Nodup
  good : Bool.L.Good [] t
  linked : ∀ d, ∀ D ∈ levels t d, REP51.Linked W D

theorem Typed.of_within {W : REP51.World} {t : Bool.L} (hW : (W.map Prod.fst).Nodup) (ht : Within W [] t)
    (hG : Bool.L.Good [] t) : Typed W t := ⟨hW, hG, linkedTree ht hG⟩

/-- The assignments of a list of paths: for each the product over its unread places. -/
def mass (W : REP51.World) (l : List DecisionMap) : Nat := (l.map (REP51.size W)).sum

/-- The assignments of the paths that wait when the budget is spent. -/
def waiting (W : REP51.World) (t : Bool.L) (budget : Nat) : Nat := mass W (round t budget).2

/-- The bounds from the answers and the waiting paths. -/
def bounds (W : REP51.World) (g : Answer Bool.L → Bool) (answers : List (Answer Bool.L)) (queue : List DecisionMap) (v : Bool) :
    Between :=
  let l := REP51.shares W (occurrences g v answers)
  ⟨l, l + mass W queue⟩

/-- **The bounds for the value `v`** with a node budget. -/
def between (W : REP51.World) (g : Answer Bool.L → Bool) (t : Bool.L) (budget : Nat) (v : Bool) : Between :=
  bounds W g (round t budget).1.answers (round t budget).2 v

theorem mass_append (W : REP51.World) (l l' : List DecisionMap) : mass W (l ++ l') = mass W l + mass W l' := by
  unfold mass; rw [List.map_append, List.sum_append]

theorem shares_mass (W : REP51.World) (l : List (Answer Bool.L)) : REP51.shares W l = mass W (l.map Answer.map) := by
  unfold REP51.shares mass; rw [List.map_map]; rfl

theorem mass_zero {W : REP51.World} : ∀ {l : List DecisionMap}, mass W l = 0 ↔ ∀ D ∈ l, REP51.size W D = 0
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | D :: l => by
    have e : mass W (D :: l) = REP51.size W D + mass W l := rfl
    have ih := mass_zero (W := W) (l := l)
    constructor
    · intro h E hE
      rw [e] at h
      rcases List.mem_cons.mp hE with rfl | hE
      · exact Nat.eq_zero_of_add_eq_zero_right h
      · exact ih.mp (Nat.eq_zero_of_add_eq_zero_left h) E hE
    · intro h
      rw [e, h D List.mem_cons_self, ih.mpr fun E hE => h E (List.mem_cons_of_mem _ hE)]

section Tree

variable {W : REP51.World} {t : Bool.L} (hT : Typed W t)
include hT

/-! ## Paths and assignments -/

/-- A node of the search stands for the assignments that satisfy it. -/
theorem node_size {D : DecisionMap} {d : Nat} (hD : D ∈ levels t d) : region W D = REP51.size W D :=
  region_size hT.nodup (REP28.levels_wellScoped (α := Bool.L) hT.good ⟨d, hD⟩) (hT.linked d D hD)

/-- **A node has size 0 exactly if no assignment satisfies it.** -/
theorem size_zero_iff {D : DecisionMap} {d : Nat} (hD : D ∈ levels t d) :
    REP51.size W D = 0 ↔ ∀ x ∈ REP41.all (record W), satB (val (assign x)) D = false := by
  rw [← node_size hT hD]
  unfold region
  refine ⟨fun h x hx => ?_, fun h => countP_zero fun x hx hs => by rw [h x hx] at hs; cases hs⟩
  cases hs : satB (val (assign x)) D with
  | false => rfl
  | true => exact absurd h (Nat.ne_of_gt (List.countP_pos_iff.mpr ⟨x, hx, hs⟩))

/-- The sizes of nodes, assignment by assignment. -/
theorem mass_swap {l : List DecisionMap} (h : ∀ D ∈ l, ∃ d, D ∈ levels t d) :
    mass W l = ((REP41.all (record W)).map fun x => l.countP (satB (val (assign x)))).sum :=
  (congrArg List.sum (List.map_congr_left fun D hD => (h D hD).elim fun _ hd => (node_size hT hd).symm)).trans
    (count_swap (fun x D => satB (val (assign x)) D) (REP41.all (record W)) l)

omit hT in
theorem answers_nodes (budget : Nat) (p : Answer Bool.L → Bool) :
    ∀ D ∈ ((round t budget).1.answers.filter p).map Answer.map, ∃ d, D ∈ levels t d := fun D hD => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hD
  exact round_nodes t budget _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mp ha).1)))

/-! ## The bounds hold -/

/-- **The assignments with the value `v` lie between the bounds**, whatever the budget. -/
theorem valued_between (budget : Nat) {g : Answer Bool.L → Bool} (hg : Reads g (round t budget).1.answers) (v : Bool) :
    (between W g t budget v).low ≤ REP51.valued W t v ∧ REP51.valued W t v ≤ (between W g t budget v).high := by
  unfold between bounds occurrences
  dsimp only
  rw [shares_mass, mass_swap hT (answers_nodes budget _),
    mass_swap hT (l := (round t budget).2) (fun D hD => round_nodes t budget D (List.mem_append_right _ hD)), ← sum_add]
  unfold REP51.valued
  rw [countP_sum]
  constructor <;> refine sum_le fun x _ => ?_
  · rcases Nat.eq_zero_or_pos ((((round t budget).1.answers.filter fun a => decide (g a = v)).map Answer.map).countP
      (satB (val (assign x)))) with h | h
    · rw [h]; exact Nat.zero_le _
    · obtain ⟨D, hD, hs⟩ := List.countP_pos_iff.mp h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hD
      obtain ⟨ha, hv⟩ := List.mem_filter.mp ha
      have hx : Semantics.sem (val (assign x)) t = .value v := by
        rw [answer_sem hT.good budget ha (val_coherent _) ((satB_iff _ _).mp hs), hg a ha, of_decide_eq_true hv]
      rw [decide_eq_true hx]
      refine Nat.le_trans (List.Sublist.countP_le ?_) (at_most_one t budget (val (assign x)))
      exact ((List.filter_sublist.map _).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
  · cases hq : decide (Semantics.sem (val (assign x)) t = .value v) with
    | false => exact Nat.zero_le _
    | true =>
      rcases placed hT.good budget (val_coherent _) (of_decide_eq_true hq) with ⟨a, ha, hs, hi⟩ | ⟨D, hD, hs⟩
      · exact Nat.le_trans (List.countP_pos_iff.mpr ⟨a.map, List.mem_map_of_mem (List.mem_filter.mpr
          ⟨ha, decide_eq_true (Sem.value.inj ((hg a ha _).symm.trans hi))⟩), (satB_iff _ _).mpr hs⟩) (Nat.le_add_right _ _)
      · exact Nat.le_trans (List.countP_pos_iff.mpr ⟨D, hD, (satB_iff _ _).mpr hs⟩) (Nat.le_add_left _ _)

/-! ## More budget never widens them -/

/-- **The children of a node stand for no more assignments than the node.** -/
theorem mass_kids {D : DecisionMap} {d : Nat} (hD : D ∈ levels t d) : mass W (kids t D) ≤ REP51.size W D := by
  rw [mass_swap hT fun E hE => ⟨d + 1, List.mem_flatMap.mpr ⟨D, hD, hE⟩⟩, ← node_size hT hD]
  unfold region
  rw [countP_sum]
  refine sum_le fun x _ => ?_
  have one : (kids t D).countP (satB (val (assign x))) ≤ 1 :=
    countP_le_one ((kids_forks t D).imp fun h h₁ h₂ => h.apart ((satB_iff _ _).mp h₁) ((satB_iff _ _).mp h₂))
  rcases Nat.eq_zero_or_pos ((kids t D).countP (satB (val (assign x)))) with h | h
  · rw [h]; exact Nat.zero_le _
  · obtain ⟨E, hE, hs⟩ := List.countP_pos_iff.mp h
    have : satB (val (assign x)) D = true :=
      (satB_iff _ _).mpr fun e he => (satB_iff _ _).mp hs e ((kids_suffix hE).subset he)
    rw [this]; exact one

theorem step_within (g : Answer Bool.L → Bool) (b : Nat) (v : Bool) :
    (between W g t (b + 1) v).Within (between W g t b v) ∧ waiting W t (b + 1) ≤ waiting W t b := by
  have hn := fun D (hD : D ∈ (round t b).2) => round_nodes t b D (List.mem_append_right _ hD)
  unfold between bounds waiting Between.Within
  rw [round_succ]
  cases hr : (round t b).2 with
  | nil =>
    have : round t b = ((round t b).1, []) := Prod.ext rfl hr
    rw [this]
    exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, Nat.le_refl _⟩
  | cons D rest =>
    have e : round t b = ((round t b).1, D :: rest) := Prod.ext rfl hr
    obtain ⟨d, hd⟩ := hn D (by rw [hr]; exact List.mem_cons_self)
    have hk := mass_kids hT hd
    rw [e]
    dsimp only [next]
    have hm : mass W (D :: rest) = REP51.size W D + mass W rest := rfl
    rw [mass_append, hm]
    cases hq : Normalize.probe D t with
    | value a =>
      rw [show kids t D = [] from kids_of_ends (by rw [hq]; trivial)]
      have hz : mass W [] = 0 := rfl
      rw [hz]
      dsimp only [Account.file]
      by_cases h : g ⟨a, D⟩ = v
      · have : REP51.shares W (occurrences g v (⟨a, D⟩ :: (round t b).1.answers)) =
            REP51.size W D + REP51.shares W (occurrences g v (round t b).1.answers) := by
          unfold occurrences; rw [List.filter_cons_of_pos (p := fun a => decide (g a = v)) (decide_eq_true h)]; rfl
        rw [this]; exact ⟨⟨by omega, by omega⟩, by omega⟩
      · have : occurrences g v (⟨a, D⟩ :: (round t b).1.answers) = occurrences g v (round t b).1.answers :=
          List.filter_cons_of_neg (p := fun a => decide (g a = v)) fun h' => h (of_decide_eq_true h')
        rw [this]; exact ⟨⟨by omega, by omega⟩, by omega⟩
    | _ => exact ⟨⟨Nat.le_refl _, by dsimp only [Account.file]; omega⟩, by omega⟩

/-- **A larger budget gives bounds inside the old ones.** The result may be unread. -/
theorem nested (g : Answer Bool.L → Bool) {b c : Nat} (h : b ≤ c) (v : Bool) :
    (between W g t c v).Within (between W g t b v) ∧ waiting W t c ≤ waiting W t b := by
  induction h with
  | refl => exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, Nat.le_refl _⟩
  | @step m _ ih =>
    have s := step_within hT g m v
    exact ⟨⟨Nat.le_trans ih.1.1 s.1.1, Nat.le_trans s.1.2 ih.1.2⟩, Nat.le_trans s.2 ih.2⟩

end Tree

/-! ## When they meet -/

/-- **The bounds meet exactly if the waiting paths have no assignment together.** The queue may be nonempty. -/
theorem meet_iff (W : REP51.World) (g : Answer Bool.L → Bool) (t : Bool.L) (budget : Nat) (v : Bool) :
    (between W g t budget v).low = (between W g t budget v).high ↔ waiting W t budget = 0 :=
  ⟨fun h => Nat.add_left_cancel (h.symm.trans (Nat.add_zero _).symm), fun h =>
    (Nat.add_zero _).symm.trans (congrArg (_ + ·) h.symm)⟩

/-- **So each waiting path stands for nothing.** -/
theorem waiting_zero (W : REP51.World) (t : Bool.L) (budget : Nat) :
    waiting W t budget = 0 ↔ ∀ D ∈ (round t budget).2, REP51.size W D = 0 := mass_zero

/-- **Once nothing waits that has an assignment, the search may stop**: both bounds are the count, now and with every larger
budget. -/
theorem meet_exact {W : REP51.World} {t : Bool.L} (hT : Typed W t) {g : Answer Bool.L → Bool} {b c : Nat}
    (h₀ : waiting W t b = 0) (h : b ≤ c) (hg : Reads g (round t b).1.answers) (v : Bool) :
    between W g t c v = ⟨REP51.valued W t v, REP51.valued W t v⟩ := by
  have hv := valued_between hT b hg v
  have hn := (nested hT g h v).1
  have hc := (meet_iff W g t c v).mpr (Nat.eq_zero_of_le_zero (h₀ ▸ (nested hT g h v).2))
  have hb := (meet_iff W g t b v).mpr h₀
  have h₁ := hn.1
  have h₂ := hn.2
  have ext : ∀ {a b : Between}, a.low = b.low → a.high = b.high → a = b := fun {a b} h h' => by
    cases a; cases b; cases h; cases h'; rfl
  exact ext (by dsimp only; omega) (by dsimp only; omega)

/-- Every type inside a description has a value. -/
def full : {k : REP41.Kind} → Ty k → Bool
  | _, .data cs => decide (0 < (Ty.data cs).size) && full cs
  | _, .none => true
  | _, .alt fs cs => full fs && full cs
  | _, .nil => true
  | _, .field t fs => full t && full fs

theorem leavesAt_full {D : DecisionMap} : ∀ {k : REP41.Kind} (t : Ty k) (i : Loc k), full t = true →
    ∀ e ∈ leavesAt D t i, 0 < e.2.size
  | _, .data cs, i, h, e, he => by
    simp only [full, Bool.and_eq_true] at h
    simp only [leavesAt] at he
    split at he
    · cases List.mem_singleton.mp he; exact of_decide_eq_true h.1
    · cases he
    · exact leavesAt_full cs _ h.2 e he
  | _, .none, _, _, _, he => nomatch he
  | _, .alt fs _, (i, 0), h, e, he => leavesAt_full fs (i, 0) (Bool.and_eq_true _ _ ▸ h).1 e he
  | _, .alt _ cs, (i, k + 1), h, e, he => leavesAt_full cs (i, k) (Bool.and_eq_true _ _ ▸ h).2 e he
  | _, .nil, _, _, _, he => nomatch he
  | _, .field t fs, (i, q), h, e, he => (List.mem_append.mp he).elim
      (leavesAt_full t (.arg q i) (Bool.and_eq_true _ _ ▸ h).1 e) (leavesAt_full fs (i, q + 1) (Bool.and_eq_true _ _ ▸ h).2 e)

/-- If every type inside the world has a value, each path stands for an assignment. -/
theorem size_pos {D : DecisionMap} {W : REP51.World} (hF : ∀ e ∈ W, full e.2 = true) : 0 < REP51.size W D := by
  have go : ∀ {W : REP51.World}, (∀ e ∈ W, full e.2 = true) → ∀ e ∈ leaves D W, 0 < e.2.size := by
    intro W
    induction W with
    | nil => exact fun _ _ h => nomatch h
    | cons w W ih =>
      obtain ⟨p, t⟩ := w
      exact fun hF e he => (List.mem_append.mp he).elim (leavesAt_full t (.prog p) (hF _ List.mem_cons_self) e)
        (ih (fun e he => hF e (List.mem_cons_of_mem _ he)) e)
  refine sizes_pos fun t ht => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  exact go hF e he

/-- **With values everywhere, the bounds meet exactly if the runtime's reply says that the budget sufficed.** -/
theorem meet_iff_reply {W : REP51.World} (hF : ∀ e ∈ W, full e.2 = true) (g : Answer Bool.L → Bool) (P : Program Bool.L)
    (n budget : Nat) (v : Bool) :
    (between W g (P n Supply.root) budget v).low = (between W g (P n Supply.root) budget v).high ↔
      (searchAt P n budget).flags.budgetCut = false := by
  rw [meet_iff, waiting_zero, (searchAt_round P n budget).2.2]
  cases (round (P n Supply.root) budget).2 with
  | nil => exact ⟨fun _ => rfl, fun _ _ h => (nomatch h)⟩
  | cons D rest =>
    exact ⟨fun h => absurd (h D List.mem_cons_self) (Nat.ne_of_gt (size_pos hF)), fun h => nomatch h⟩

/-! ## Source values -/

/-- **An explicit decoding.** `dec` reads an assignment as a source value, and `f` is the source's result, if it has one. Then the
assignments with the value `v` are the source values with the result `v`. -/
theorem valued_source {W : REP51.World} {t : Bool.L} {δ : Type} (dec : Val (record W) → δ) {xs : List δ}
    (hd : ((REP41.all (record W)).map dec).Perm xs) {f : δ → Option Bool} {v : Bool}
    (hf : ∀ x ∈ REP41.all (record W), decide (Semantics.sem (val (assign x)) t = .value v) = decide (f (dec x) = some v)) :
    REP51.valued W t v = xs.countP fun y => decide (f y = some v) := by
  rw [← hd.countP_eq, List.countP_map]
  exact List.countP_congr fun x hx => by rw [hf x hx]; rfl

/-- **The source's count lies between the bounds.** -/
theorem source_between {W : REP51.World} {t : Bool.L} (hT : Typed W t) {δ : Type} (dec : Val (record W) → δ) {xs : List δ}
    (hd : ((REP41.all (record W)).map dec).Perm xs) {f : δ → Option Bool} {v : Bool}
    (hf : ∀ x ∈ REP41.all (record W), decide (Semantics.sem (val (assign x)) t = .value v) = decide (f (dec x) = some v))
    (budget : Nat) {g : Answer Bool.L → Bool} (hg : Reads g (round t budget).1.answers) :
    (between W g t budget v).low ≤ (xs.countP fun y => decide (f y = some v)) ∧
      (xs.countP fun y => decide (f y = some v)) ≤ (between W g t budget v).high := by
  rw [← valued_source dec hd hf]; exact valued_between hT budget hg v

/-! ## One traversal for the reply and the bounds -/

section Measured

variable {α : Type} [Normalize α]

/-- The runtime's `bfs`, which also hands back the paths that still wait. -/
def bfsRest (t : α) : Nat → List DecisionMap → List DecisionMap → Result α → Result α × List DecisionMap
  | 0, [], [], r => (r, [])
  | 0, front, back, r => ({ r with flags := { r.flags with budgetCut := true } }, front ++ back.reverse)
  | b + 1, D :: front, back, r =>
    let (cs, r') := visit t D r
    bfsRest t b front (cs.reverse ++ back) r'
  | b + 1, [], back, r =>
    match back.reverse with
    | [] => (r, [])
    | D :: front =>
      let (cs, r') := visit t D r
      bfsRest t b front cs.reverse r'

theorem bfsRest_eq (t : α) : ∀ (b : Nat) (front back : List DecisionMap) (r : Result α) (l : Account α),
    bfsRest t b front back r = (bfs t b front back r, (tour t b front back l).2)
  | 0, [], [], _, _ => rfl
  | 0, [], _ :: _, _, _ => rfl
  | 0, _ :: _, _, _, _ => rfl
  | b + 1, D :: front, back, r, l => bfsRest_eq t b _ _ _ _
  | b + 1, [], back, r, l => by
    rw [bfsRest, bfs, tour]
    cases back.reverse with
    | nil => rfl
    | cons D front => exact bfsRest_eq t b _ _ _ _

end Measured

/-- **The reply and the bounds from one traversal.** -/
def measured (W : REP51.World) (g : Answer Bool.L → Bool) (P : Program Bool.L) (n budget : Nat) :
    Result Bool.L × (Bool → Between) :=
  let r := bfsRest (P n Supply.root) budget [[]] [] ⟨[], Flags.none, 0⟩
  let reply := { r.1 with answers := r.1.answers.reverse }
  (reply, bounds W g reply.answers r.2)

/-- **The runtime's reply is unchanged**: answers, flags and the number of nodes. -/
theorem measured_reply (W : REP51.World) (g : Answer Bool.L → Bool) (P : Program Bool.L) (n budget : Nat) :
    (measured W g P n budget).1 = searchAt P n budget := by
  unfold measured searchAt
  rw [bfsRest_eq _ _ _ _ _ .empty]

/-- **And the bounds are those above.** -/
theorem measured_between (W : REP51.World) (g : Answer Bool.L → Bool) (P : Program Bool.L) (n budget : Nat) (v : Bool) :
    (measured W g P n budget).2 v = between W g (P n Supply.root) budget v := by
  have h : (measured W g P n budget).2 v = bounds W g (searchAt P n budget).answers (round (P n Supply.root) budget).2 v := by
    unfold measured searchAt round
    rw [bfsRest_eq _ _ _ _ _ .empty]
  rw [h, (searchAt_round P n budget).1]
  have : REP51.shares W (occurrences g v (round (P n Supply.root) budget).1.answers.reverse) =
      REP51.shares W (occurrences g v (round (P n Supply.root) budget).1.answers) := by
    unfold REP51.shares occurrences
    rw [List.filter_reverse, List.map_reverse, List.sum_reverse]
  unfold between bounds
  rw [this]

end Cleap.REP59
