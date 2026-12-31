import Cleap.Tests.REP184Mid
import Cleap.Tests.REP184End
import Cleap.Tests.REP184Last
import Cleap.Tests.REP184Pairs
import Cleap.Tests.REP184Weights
import Cleap.Bridge.REP121Order
import Cleap.Tests.REP173Four

/-!
# Cleap.Tests.REP184Board: a short word of four fields leaves no table (step REP184)

doc/TASK-LEAN-AFTER-1508.md (#1570), "REP184"; results in doc/reports/REPORT-REP184.md. The seven fields are 0 to 6, in
the order of the pairs. The spare tail `s` has four neighbours backwards, and three of them have a tight face.

* `Board`: what is known then. `Board.table`: each tight face has one of six tables.
* `Board.fit`: two tables of tight faces have no pair of tails for one demand.
* **`Board.middle`**: `s` isn't `4321`. The face without 6 has no table.
* **`Board.first`**: `s` is `3210` only if there are 1,964 tails or more. Then 0, 1 and 2 have the tight faces, the face
  without 6 has one table, and this makes 974 tails. The others are counted by the weights.
-/

namespace Cleap.Tests.REP184

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse
open Absent (Word Upto Kind.word)
open Cleap.Tests.REP110 (S₆ good₆)
open Cleap.Tests.REP74 (six)
open Cleap.Tests.REP163 (cap fields)

set_option Elab.async false
set_option maxRecDepth 100000

/-- **The spare tail `s` in the order of the pairs.** Each of its fields but `g` has a tight face. -/
structure Board (V : List Word) (s : Word) (g : Nat) : Prop where
  empty : [] ∈ V
  nodup : ∀ w ∈ V, w.Nodup
  over : ∀ w ∈ V, ∀ x ∈ w, x ∈ List.range 7
  serves : Serves (List.range 7) V
  absent : s ∉ V
  runs : Runs V (List.range 7)
  tight : ∀ x ∈ s, x ≠ g → Tight (keep (without x (List.range 7)) V) (without x (List.range 7))
  face : Rest.Surplus (keep (List.range 6) V) (List.range 6) [s]

namespace Board
variable {V : List Word} {s : Word} {g : Nat}

/-- The tails of table `b` without the field `x`. -/
def Has (V : List Word) (x b : Nat) : Prop := ∀ i, Kind.word six 6 x b i ∈ V

/-- **A tight face has one of the six tables**, with its fields in their order. -/
theorem table (B : Board V s g) {x : Nat} (hx : x ∈ s) (ne : x ≠ g) (h₇ : x < 7) : ∃ b < 6, Has V x b := by
  have T := B.tight x hx ne
  obtain ⟨q, b, p, r, hb, h⟩ := Absent.face_of REP94.complete (Nat.le_of_lt_succ h₇) T
  have e : q = without x (List.range 7) := T.runs_unique p (fun y hy => p.mem_iff.mp hy) r
    ((B.runs.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb h => mem_keep.mpr
      ⟨h, fun y hy => (List.mem_cons.mp hy).elim (· ▸ ha) fun hy => List.mem_singleton.mp hy ▸ hb⟩)
  refine ⟨b, hb, fun i => ?_⟩
  have := (mem_keep.mp (h i)).1
  rw [e] at this
  show Absent.Face.at six ⟨b, Absent.era x (Upto 6)⟩ i ∈ V
  rw [Absent.era_eq]
  exact this

theorem no_field {t : Nat} {w : Word} (h : (!w.any (Nat.beq t)) = true) : t ∉ w := fun m => by
  rw [List.any_eq_true.mpr ⟨t, m, Nat.beq_refl t⟩] at h
  cases h

theorem of_inFace {x b : Nat} {w : Word} (H : Has V x b) (h : inFace x b w = true) : w ∈ V := by
  obtain ⟨i, _, e⟩ := List.any_eq_true.mp h
  exact Absent.same_iff.mp e ▸ H i

/-- **One demand of a tight face has one tail.** -/
theorem not_ok (B : Board V s g) {h : Hint} (ht : h.t ∈ s) (ne : h.t ≠ g) (hu : h.u ∈ V)
    (hv : h.v ∈ V) : h.ok = false := by
  cases c : h.ok with
  | false => rfl
  | true =>
    unfold Hint.ok at c
    obtain ⟨c, c₆⟩ := Bool.and_eq_true_iff.mp c
    obtain ⟨c, c₅⟩ := Bool.and_eq_true_iff.mp c
    obtain ⟨c, c₄⟩ := Bool.and_eq_true_iff.mp c
    obtain ⟨c, c₃⟩ := Bool.and_eq_true_iff.mp c
    obtain ⟨c₁, c₂⟩ := Bool.and_eq_true_iff.mp c
    have inside {w : Word} (hw : w ∈ V) (no : h.t ∉ w) : w ∈ keep (without h.t (List.range 7)) V := mem_keep.mpr
      ⟨hw, fun x hx => mem_without.mpr ⟨B.over w hw x hx, fun e => no (e ▸ hx)⟩⟩
    have mt : h.m ≠ h.t := fun e => by rw [e, Nat.beq_refl] at c₃; cases c₃
    have e := (B.tight _ ht ne).once h.m (mem_without.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true c₄)), mt⟩) _ (inside hu (no_field c₁)) _
          (inside hv (no_field c₂))
      (by rw [← Absent.era_eq, ← Absent.era_eq]; exact Absent.same_iff.mp c₅)
    rw [Absent.same_iff.mpr e] at c₆
    cases c₆

/-- **Tables with a hint don't go together.** -/
theorem fit (B : Board V s g) {x b y c : Nat} (hx : x ∈ s) (xg : x ≠ g) (hy : y ∈ s) (yg : y ≠ g) (H : Has V x b)
    (K : Has V y c)
    {hs : List (Nat × Nat × Hint)} (h : listed hs (clash x b y c) b c = true) : False := by
  obtain ⟨e, _, h⟩ := List.any_eq_true.mp h
  have h := (Bool.and_eq_true_iff.mp h).2
  unfold clash at h
  obtain ⟨h, h₄⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  have t : e.2.2.t ∈ s ∧ e.2.2.t ≠ g := (Bool.or_eq_true_iff.mp h₁).elim
    (fun h => Nat.eq_of_beq_eq_true h ▸ ⟨hx, xg⟩) fun h => Nat.eq_of_beq_eq_true h ▸ ⟨hy, yg⟩
  rw [B.not_ok t.1 t.2 (of_inFace H h₃) (of_inFace K h₄)] at h₂
  cases h₂

/-! ## The face without the last field -/

/-- The empty tail, all pairs forwards and three fields backwards. -/
theorem sure (B : Board V s g) (hs : s.Nodup) (h₄ : 4 ≤ s.length) : ∀ v ∈ Single.sure, v ∈ keep (List.range 6) V := by
  have ho : [] ∈ keep (List.range 6) V := mem_keep.mpr ⟨B.empty, nofun⟩
  have pair {a b : Nat} (h : a < b) (hb : b < 6) : [a, b] ∈ keep (List.range 6) V := by
    have : [a, b] ∈ V := by
      have := List.pairwise_iff_getElem.mp B.runs a b (by rw [List.length_range]; omega)
          (by rw [List.length_range]; omega) h
      rwa [List.getElem_range, List.getElem_range] at this
    refine mem_keep.mpr ⟨this, fun y hy => List.mem_range.mpr ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.lt_trans h hb
    · exact List.mem_singleton.mp hy ▸ hb
  intro v hv
  rcases Single.of_sure hv with rfl | ⟨a, b, h₁, h₂, rfl⟩ | ⟨a, b, c, h₁, h₂, h₃, rfl⟩
  · exact ho
  · exact pair h₁ h₂
  · exact B.face.line_three (Absent.range_nodup _) ho (fun r hr => List.mem_singleton.mp hr ▸ ⟨hs, h₄⟩)
      (pair h₁ (Nat.lt_trans h₂ h₃)) (pair h₂ h₃)

theorem sure_nodup : Single.sure.Nodup := by decide +kernel

/-- **What a check says.** -/
theorem checked (B : Board V s g) (hs : s.Nodup) (h₄ : 4 ≤ s.length) (hl : ∀ x ∈ s, x < 6) {known : List Word}
    {U : Option (List Word)}
    {ps : List Quiet.Share} (K : ∀ v ∈ known, v ∈ V ∧ 6 ∉ v) (hU : ∀ u ∈ U.toList, ∀ v ∈ u, v ∈ S₆.words)
        (hp : Quiet.Covers ps) (he : ps ≠ [])
    (h : ∀ p ∈ ps, check s known U p = true) : Quiet.Has (keep (List.range 6) V) U := by
  have ho : [] ∈ keep (List.range 6) V := mem_keep.mpr ⟨B.empty, nofun⟩
  have no : s ∉ keep (List.range 6) V := fun h => B.absent (mem_keep.mp h).1
  have S := Lacks.of_surplus B.face (Absent.range_nodup _) ho (B.face.distinct (Absent.range_nodup _) (by decide) ho no)
    fun v hv => List.mem_singleton.mp hv ▸ no
  refine Quiet.forced_sound (k := 11) good₆ S (by decide) (fun v hv => List.mem_singleton.mp hv ▸
      ⟨hs, fun x hx => List.mem_range.mpr (hl x hx)⟩)
    ⟨sure_nodup, B.sure hs h₄⟩ (fun v hv => ?_) hU hp he h
  obtain ⟨hv, no⟩ := K v hv
  refine mem_keep.mpr ⟨hv, fun x hx => List.mem_range.mpr ?_⟩
  have := List.mem_range.mp (B.over v hv x hx)
  have : x ≠ 6 := fun e => no (e ▸ hx)
  omega

theorem of_low {x b : Nat} (H : Has V x b) : ∀ v ∈ low x b, v ∈ V ∧ 6 ∉ v := fun v hv => by
  obtain ⟨hv, no⟩ := List.mem_filter.mp hv
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  exact ⟨H i, no_field no⟩

/-- Some of the tables have the same tails without the last field. This one stands for table `b`. -/
def rep (b : Nat) : Nat := if b = 2 then 2 else if b = 1 ∨ b = 5 then 1 else 0

theorem rep_low : ∀ x ∈ [0, 2], ∀ b < 6, ((low x (rep b)).all fun v => (low x b).any (Absent.same v)) = true :=
    by decide +kernel

theorem of_rep {x b : Nat} (hx : x ∈ [0, 2]) (hb : b < 6) (H : Has V x b) : ∀ v ∈ low x (rep b), v ∈ V ∧ 6 ∉ v :=
    fun v hv => by
  obtain ⟨u, hu, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp (rep_low x hx b hb) v hv)
  exact Absent.same_iff.mp e ▸ of_low H u hu

theorem rep_cases (b : Nat) : rep b = 2 ∧ b = 2 ∨ rep b = 1 ∨ rep b = 0 := by
  unfold rep
  by_cases h : b = 2
  · rw [ite_eq_left h]
    exact .inl ⟨rfl, h⟩
  · rw [ite_eq_right h]
    by_cases h : b = 1 ∨ b = 5
    · rw [ite_eq_left h]
      exact .inr (.inl rfl)
    · rw [ite_eq_right h]
      exact .inr (.inr rfl)

/-- One certificate, or three. -/
theorem of_whole {s : Word} {known : List Word} {U : Option (List Word)} {cs : List (List Nat)}
    (h : check s known U ((Quiet.whole cs).getD 0 ⟨id, []⟩) = true) : ∀ p ∈ Quiet.whole cs, check s known U p = true :=
  fun _ hp => List.mem_singleton.mp hp ▸ h

theorem of_thirds {s : Word} {known : List Word} {U : Option (List Word)} {a b c : List (List Nat)}
    (h₀ : check s known U ((Quiet.thirds a b c).getD 0 ⟨id, []⟩) = true)
        (h₁ : check s known U ((Quiet.thirds a b c).getD 1 ⟨id, []⟩) = true)
    (h₂ : check s known U ((Quiet.thirds a b c).getD 2 ⟨id, []⟩) = true) : ∀ p ∈ Quiet.thirds a b c,
        check s known U p = true
  | _, .head _ => h₀
  | _, .tail _ (.head _) => h₁
  | _, .tail _ (.tail _ (.head _)) => h₂

/-! ## The short word in the middle -/

theorem inner_ok : ∀ b < 6, b ≠ 2 → ∀ c < 6, listed inner (clash 1 b 4 c) b c = true := by decide +kernel
theorem outer_ok : ∀ b < 6, ∀ c < 6, ¬ (b = 2 ∧ c = 0) → listed outer (clash 1 b 3 c) b c = true := by decide +kernel
theorem first_ok : ∀ b < 6, ∀ c < 6, listed first (clash 0 b 3 c) b c = true := by decide +kernel

/-- **No board has the short word `4321`.** -/
theorem middle (B : Board V [4, 3, 2, 1] g) : False := by
  have shut {known : List Word} {ps : List Quiet.Share} (K : ∀ v ∈ known, v ∈ V ∧ 6 ∉ v) (hp : Quiet.Covers ps)
      (he : ps ≠ [])
      (h : ∀ p ∈ ps, check [4, 3, 2, 1] known none p = true) : False :=
    B.checked (U := none) (by decide) (by decide) (by decide) K (fun _ h => nomatch h) hp he h
  by_cases e : g = 1
  · -- The field 2 has a tight face.
    have ne : 2 ≠ g := fun h => nomatch h.trans e
    obtain ⟨b, hb, H⟩ := B.table (x := 2) (by decide) ne (by decide)
    have K := of_rep (by decide) hb H
    rcases rep_cases b with ⟨r, _⟩ | r | r <;> rw [r] at K
    · exact shut K (Quiet.thirds_covers _ _ _) (List.cons_ne_nil _ _) (of_thirds mid2a₁ mid2a₂ mid2a₃)
    · exact shut K (Quiet.whole_covers _) (List.cons_ne_nil _ _) (of_whole mid2c)
    · exact shut K (Quiet.thirds_covers _ _ _) (List.cons_ne_nil _ _) (of_thirds mid2b₁ mid2b₂ mid2b₃)
  · obtain ⟨b, hb, H⟩ := B.table (x := 1) (by decide) (Ne.symm e) (by decide)
    have two : b = 2 := Decidable.byContradiction fun no => by
      by_cases e₃ : 3 = g
      · have ne : 4 ≠ g := fun h => nomatch h.trans e₃.symm
        obtain ⟨c, hc, K⟩ := B.table (x := 4) (by decide) ne (by decide)
        exact B.fit (by decide) (Ne.symm e) (by decide) ne H K (inner_ok b hb no c hc)
      · obtain ⟨c, hc, K⟩ := B.table (x := 3) (by decide) e₃ (by decide)
        exact B.fit (by decide) (Ne.symm e) (by decide) e₃ H K (outer_ok b hb c hc fun h => no h.1)
    subst two
    exact shut (of_low H) (Quiet.thirds_covers _ _ _) (List.cons_ne_nil _ _) (of_thirds mid1₁ mid1₂ mid1₃)

/-! ## The short word at the start -/

theorem more_ok : (more.all fun v => decide v.Nodup && v.all fun x => Nat.blt x 6) = true := by decide +kernel

/-- A list has two tails for one demand of the face without `y`. -/
def beside (y c : Nat) (h : Hint) : Bool :=
  Nat.beq h.t y && h.ok && inFace y c h.u && (more.any (Absent.same h.v) || (low 0 2).any (Absent.same h.v))

theorem second_ok : ∀ c < 6, c ≠ 2 → listed second (beside 1 c) c 0 = true := by decide +kernel
theorem third_ok : ∀ c < 6, c ≠ 2 → listed third (beside 2 c) c 0 = true := by decide +kernel

theorem kept_nodup : kept.Nodup :=
  (REP163.fresh_nodup (f := Open.place [1957, 326, 65, 16, 5, 2, 1] []) (seen := 0) (by decide +kernel)).1

theorem kept_length : kept.length = 974 := by decide +kernel

/-- **A board with the short word `3210` has 1,964 tails or more.** -/
theorem first_least (B : Board V [3, 2, 1, 0] g) : 1964 ≤ V.length := by
  have shut {known : List Word} {U : Option (List Word)} {ps : List Quiet.Share} (K : ∀ v ∈ known, v ∈ V ∧ 6 ∉ v)
      (hU : ∀ u ∈ U.toList, ∀ v ∈ u, v ∈ S₆.words) (hp : Quiet.Covers ps) (he : ps ≠ [])
      (h : ∀ p ∈ ps, check [3, 2, 1, 0] known U p = true) : Quiet.Has (keep (List.range 6) V) U :=
    B.checked (by decide) (by decide) (by decide) K hU hp he h
  by_cases e : g = 3
  case neg =>
    -- The fields 0 and 3 don't both have a tight face.
    obtain ⟨c, hc, K⟩ := B.table (x := 3) (by decide) (Ne.symm e) (by decide)
    by_cases e₀ : 0 = g
    · have ne : 1 ≠ g := fun h => nomatch h.trans e₀.symm
      obtain ⟨b, hb, H⟩ := B.table (x := 1) (by decide) ne (by decide)
      by_cases bc : b = 2 ∧ c = 0
      · obtain ⟨rfl, rfl⟩ := bc
        exact (shut (U := none) (fun v hv => (List.mem_append.mp hv).elim (of_low H v) (of_low K v))
            (fun _ h => nomatch h)
          (Quiet.whole_covers _) (List.cons_ne_nil _ _) (of_whole end13)).elim
      · exact (B.fit (by decide) ne (by decide) (Ne.symm e) H K (outer_ok b hb c hc bc)).elim
    · obtain ⟨b, hb, H⟩ := B.table (x := 0) (by decide) e₀ (by decide)
      exact (B.fit (by decide) e₀ (by decide) (Ne.symm e) H K (first_ok b hb c hc)).elim
  case pos =>
    subst e
    obtain ⟨b, hb, H⟩ := B.table (x := 0) (by decide) (by decide) (by decide)
    have L := of_rep (by decide) hb H
    rcases rep_cases b with ⟨r, two⟩ | r | r <;> rw [r] at L
    · subst two
      have M : ∀ v ∈ more, v ∈ V := fun v hv => (mem_keep.mp (shut (U := some more) L (fun u hu v hv => by
        cases List.mem_singleton.mp hu
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp more_ok v hv)
        have small : ∀ x ∈ v, x ∈ List.range 6 := fun x hx => List.mem_range.mpr
            (Nat.blt_eq.mp (List.all_eq_true.mp h₂ x hx))
        exact good₆.all v (of_decide_eq_true h₁) small (length_le_of_nodup (of_decide_eq_true h₁) small))
        (Quiet.thirds_covers _ _ _) (List.cons_ne_nil _ _) (of_thirds last₁ last₂ last₃) v hv)).1
      -- The other two tight faces have the same table.
      have same {y : Nat} (hy : y ∈ [3, 2, 1, 0]) (ne : y ≠ 3) (h₇ : y < 7) {hs : List (Nat × Nat × Hint)}
          (ok : ∀ c < 6, c ≠ 2 → listed hs (beside y c) c 0 = true) : Has V y 2 := by
        obtain ⟨c, hc, K⟩ := B.table hy ne h₇
        by_cases two : c = 2
        · exact two ▸ K
        obtain ⟨e, _, h⟩ := List.any_eq_true.mp (ok c hc two)
        have h := (Bool.and_eq_true_iff.mp h).2
        unfold beside at h
        obtain ⟨h, h₄⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        have t := Nat.eq_of_beq_eq_true h₁
        have hv : e.2.2.v ∈ V := by
          rcases Bool.or_eq_true_iff.mp h₄ with h | h
          · obtain ⟨v, hv, e⟩ := List.any_eq_true.mp h
            exact Absent.same_iff.mp e ▸ M v hv
          · obtain ⟨v, hv, e⟩ := List.any_eq_true.mp h
            exact Absent.same_iff.mp e ▸ (L v hv).1
        rw [B.not_ok (t ▸ hy) (t ▸ ne) (of_inFace K h₃) hv] at h₂
        cases h₂
      have H₁ := same (y := 1) (by decide) (by decide) (by decide) second_ok
      have H₂ := same (y := 2) (by decide) (by decide) (by decide) third_ok
      have there : ∀ w ∈ kept, w ∈ V := fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · obtain ⟨b, hb, i, rfl⟩ := REP173.words_mem h
          match b, hb with
          | _, .head _ => exact H i
          | _, .tail _ (.head _) => exact H₁ i
          | _, .tail _ (.tail _ (.head _)) => exact H₂ i
        · exact M w (List.mem_filter.mp h).1
      obtain ⟨loads, all⟩ := walk_sound (walk_parts root part0 part1 part2 part3 part4 part5 part6) (by decide)
          (Nat.le_refl 7)
      have h := least (D := cap) B.serves (by decide) kept_nodup there
        (fun w hw => (loads w (B.nodup w hw) (B.over w hw)).1 List.not_mem_nil) all
        fun w hw => (loads w (B.nodup w (there w hw)) (B.over w (there w hw))).2 hw
      rw [kept_length, show cap = 65535 from rfl] at h
      omega
    · exact (shut (U := none) L (fun _ h => nomatch h) (Quiet.whole_covers _) (List.cons_ne_nil _ _)
          (of_whole end0b)).elim
    · exact (shut (U := none) L (fun _ h => nomatch h) (Quiet.thirds_covers _ _ _) (List.cons_ne_nil _ _)
          (of_thirds end0a₁ end0a₂ end0a₃)).elim

end Board

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP184.Board.table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Board.table
/-- info: 'Cleap.Tests.REP184.Board.fit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Board.fit
/-- info: 'Cleap.Tests.REP184.Board.checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Board.checked
/-- info: 'Cleap.Tests.REP184.Board.middle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Board.middle
/-- info: 'Cleap.Tests.REP184.Board.first_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Board.first_least

end Cleap.Tests.REP184
