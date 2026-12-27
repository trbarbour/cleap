import Cleap.Bridge.REP80Pieces

/-!
# Cleap.Bridge.REP80Programs: nine tests of a program, in one environment (step REP80)

doc/TASK-LEAN-AFTER-867.md; doc/DESIGN.md D24, D33, Q22. A program is an environment `d` of two bits and a piece `e`. A
test is a list of demands, with at most two runs of the piece.

* `twice d e`: the environment and two runs, as one value. `word`: the bits of it that a test asks for.
* **`same_seen`**: two programs with one environment agree in a test exactly if their trees show the same.
* `Leaves₂ d`: `x₂` needs no choice at the start, or some run of `x₁` leaves a choice in it.
* **`one_env`**: in one environment with `Leaves₂`, the nine tests give `y` and `2y`.
* `on_same`, `rerun_agree`: the same tests as those of step REP70, and as clients.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open KicsLean Uses
open PairEnv (Two beside_refl)
open Reruns (log_trans log_symm)

/-! ## Tests with two runs -/

/-- A piece that gives a bit. -/
abbrev Part : Type := Tm [.shared Duo] .bit
/-- The environment, and two runs. -/
abbrev Runs : Ty := .pair Duo (.pair .bit .bit)

/-- **The environment and two runs of the piece.** -/
def twice (d : Tm [] Duo) (e : Part) : Tm [] Runs :=
  .letS d (.letN e (.pair (.var (.there .here)) (.pair (.call .here) (.call .here))))

/-- The bit of a run: the first one is `false`. -/
def runAt : Bool → Leaf Runs
  | false => .snd (.fst .bit)
  | true => .snd (.snd .bit)

/-- The bits that a test asks for, with the runs `js` still to be made. -/
def word : List Bool → List Dem → List (Leaf Runs)
  | _, [] => []
  | js, .fld l :: ds => .fst (fld l) :: word js ds
  | j :: js, .res :: ds => runAt j :: word js ds
  | [], .res :: _ => []

/-- There are enough runs for the test. -/
def Room : List Bool → List Dem → Prop
  | _, [] => True
  | js, .fld _ :: ds => Room js ds
  | _ :: js, .res :: ds => Room js ds
  | [], .res :: _ => False

/-- **The two programs agree in this test.** -/
def Same (d d' : Tm [] Duo) (e e' : Part) (w : List (Leaf Runs)) : Prop := ∀ ks,
  LikeLog (placeOf (twice d e)) (placeOf (twice d' e')) (demands w (copy (twice d e) 0 []) [] ks)
    (demands w (copy (twice d' e') 0 []) [] ks)

/-! ## The two runs -/

section Two

variable (d : Tm [] Duo) (e : Part)

/-- The supplies of the two runs. -/
def sup (j : Bool) : Supply := [0 + d.sites + cond j 1 0]

theorem twice_value : copy (twice d e) 0 [] = Pair.L.mk (envOf d) (show L (.pair .bit .bit) from
    Pair.L.mk (runOf d e (sup d false)) (runOf d e (sup d true))) := rfl

variable {d e}

theorem sup_apart : Apart d (sup d) := by
  rintro j _ ⟨q, k, rfl⟩ ⟨q', k', h, _, hk⟩
  have := (prog_inj (q := q ++ [k]) (s := []) (List.append_assoc q [k] (sup d j) ▸ h)).2
  exact Nat.not_lt.mpr (Nat.le_add_right ..) (this ▸ hk)

theorem sup_runs {j j' : Bool} (hj : j ≠ j') {i : ID} (h : Under (sup d j) i) : ¬ Under (sup d j') i := by
  obtain ⟨q, k, rfl⟩ := h
  rintro ⟨q', k', h⟩
  have := (prog_inj (q := q ++ [k]) (q' := q' ++ [k']) (s := [])
    (by rw [List.append_assoc, List.append_assoc]; exact h)).2
  have := Nat.add_left_cancel this
  revert this hj
  cases j <;> cases j' <;> decide

/-- The place of a choice in a run: the same for both. -/
def lab (e : Part) (w : List Nat) : Option Nat := match w.reverse with
  | [] => none
  | k :: rest => e.place (.cons (b := .shared Duo) () .nil) 0 k rest

theorem run_place (w : List Nat) (j : Bool) (hw : w ≠ []) : placeOf (twice d e) (.prog (w ++ sup d j)) = lab e w := by
  have h : placeOf (twice d e) (.prog (w ++ sup d j)) =
      (twice d e).place .nil 0 (0 + d.sites + cond j 1 0) w.reverse := by
    show (match (w ++ [0 + d.sites + cond j 1 0]).reverse with
      | [] => none
      | k :: rest => (twice d e).place .nil 0 k rest) = _
    rw [List.reverse_append]
    rfl
  refine h.trans ((place_body _ _ _ _ (Nat.not_lt.mpr (Nat.le_add_right ..))).trans ?_)
  unfold lab
  cases hr : w.reverse with
  | nil => exact (hw (List.reverse_eq_nil_iff.mp hr)).elim
  | cons k rest =>
    refine (ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..))).trans ?_
    cases j
    · exact (ite_eq_left (Nat.lt_succ_self _)).trans (ite_eq_left rfl)
    · exact (ite_eq_right (Nat.lt_irrefl _)).trans (ite_eq_left rfl)

theorem env_place {i : ID} (hi : OfEnv d i) : placeOf d i = placeOf (twice d e) i := by
  obtain ⟨q, k, rfl, hk, hk'⟩ := hi
  exact (placeOf_placed d k hk hk' q).trans ((placeOf_placed (twice d e)).bound k hk hk' q).symm

/-- Nothing has been decided for the runs. -/
def Start (d : Tm [] Duo) (j : Bool) (F : DecisionMap) : Prop :=
  TwoMap F ∧ ∀ i, Under (sup d j) i → F.lookup i = none

theorem start_known : Known (sup d) (Start d) := ⟨fun _ => none, fun _ _ h => ⟨h.1, fun _ hw => h.2 _ (under_of hw)⟩⟩

/-- **The piece has a tree**, one for both runs. -/
theorem tree_of (d : Tm [] Duo) (e : Part) : ∃ Q, Reads d (placeOf (twice d e)) (sup d) Q
    (fun j => demand .bit (runOf d e (sup d j))) (Start d) :=
  tr_reads (κ := Bool) sup_apart run_place 0 e (w := []) (.shared env_good .nil) .bit (Start d) start_known

/-- **What the tree of the piece shows in a test is what the program shows.** -/
theorem seen_word {Q : Pc} (hQ : Reads d (placeOf (twice d e)) (sup d) Q
    (fun j => demand .bit (runOf d e (sup d j))) (Start d)) : ∀ (ds : List Dem) (js : List Bool) {F : DecisionMap}
    {t : State}, Room js ds → js.Nodup → TwoMap F → LookOn (OfEnv d) t.1 F → (∀ j ∈ js, Start d j F) →
    Sees (placeOf (twice d e)) (fun vs _ y => vs = y) (seen (fields d (placeOf d)) Q ds t)
      (demands (word js ds) (copy (twice d e) 0 []) F)
  | [], js, F, t, _, _, _, _, _ => by
    refine ⟨[], F, fun ks => ?_, rfl⟩
    cases js <;> rfl
  | .fld l :: ds, js, F, t, hr, hn, hT, hl, hj => by
    have a := ask_sees (d := d) (P := placeOf (twice d e)) (P₀ := placeOf d) (fun _ => env_place) (l := l) hT hl
    have : demands (word js (.fld l :: ds)) (copy (twice d e) 0 []) F = fun ks => (readF d l F ks).bind fun v D ks =>
        (demands (word js ds) (copy (twice d e) 0 []) D ks).bind fun vs D ks => .ok (v :: vs) D ks := by
      cases js <;> rfl
    rw [this]
    refine a.bind (h := fun v D ks => (demands (word js ds) (copy (twice d e) 0 []) D ks).bind fun vs D ks =>
      .ok (v :: vs) D ks) fun v D y q => ?_
    obtain ⟨rfl, q₁, q₂, q₃⟩ := q
    have hr : Room js ds := by cases js <;> exact hr
    exact (seen_word hQ ds js hr hn q₂ q₁ fun j h => ⟨q₂, fun i hi =>
      (q₃ i (sup_apart j i hi)).trans ((hj j h).2 i hi)⟩).map (h := (y.1 :: ·)) fun _ _ _ q => congrArg _ q
  | .res :: ds, j :: js, F, t, hr, hn, hT, hl, hj => by
    have a := run_sees (κ := Bool) sup_apart (P₀ := placeOf d) (fun _ => env_place) hQ start_known
      (hj j List.mem_cons_self) hl
    have : demands (word (j :: js) (.res :: ds)) (copy (twice d e) 0 []) F = fun ks =>
        (demand .bit (runOf d e (sup d j)) F ks).bind fun v D ks =>
          (demands (word js ds) (copy (twice d e) 0 []) D ks).bind fun vs D ks => .ok (v :: vs) D ks := by
      cases j <;> rfl
    rw [this]
    refine a.bind (h := fun v D ks => (demands (word js ds) (copy (twice d e) 0 []) D ks).bind fun vs D ks =>
      .ok (v :: vs) D ks) fun v D y q => ?_
    obtain ⟨rfl, q₁, q₂, q₃⟩ := q
    obtain ⟨hn₁, hn₂⟩ := List.nodup_cons.mp hn
    exact (seen_word hQ ds js hr hn₂ q₂ q₁ fun j' h => ⟨q₂, fun i hi =>
      (q₃ i (sup_apart j' i hi) (sup_runs (fun e' => hn₁ (by rw [e'] at h; exact h)) hi)).trans
        ((hj j' (List.mem_cons_of_mem _ h)).2 i hi)⟩).map (h := (y.1 :: ·)) fun _ _ _ q => congrArg _ q
  | .res :: _, [], _, _, hr, _, _, _, _ => hr.elim

end Two

/-! ## One environment -/

section One

variable {d : Tm [] Duo} {e e' : Part}

/-- No decision. -/
def empty : State := ⟨[], fun _ h => (List.not_mem_nil h).elim⟩

theorem map_same {β : Type} : ∀ T : Tr β, (T.map fun y => y) = T
  | .leaf _ => rfl
  | .node _ l r => by show Tr.node _ _ _ = _; exact both₂ _ (map_same l) (map_same r)

/-- **Two programs agree in a test exactly if their trees show the same.** -/
theorem same_seen (d : Tm [] Duo) (e e' : Part) : ∃ Q Q', ∀ ds, Room [false, true] ds →
    (Same d d e e' (word [false, true] ds) ↔
      seen (fields d (placeOf d)) Q ds empty = seen (fields d (placeOf d)) Q' ds empty) := by
  obtain ⟨Q, hQ⟩ := tree_of d e
  obtain ⟨Q', hQ'⟩ := tree_of d e'
  have st : ∀ j ∈ [false, true], Start d j [] := fun _ _ => ⟨empty.2, fun _ _ => rfl⟩
  refine ⟨Q, Q', fun ds hr => ?_⟩
  have h := seen_word hQ ds [false, true] (t := empty) hr (by decide) empty.2 (fun _ _ => rfl) st
  have h' := seen_word hQ' ds [false, true] (t := empty) hr (by decide) empty.2 (fun _ _ => rfl) st
  constructor
  · intro s
    have := trees_of_like (f := fun y => y) (f' := fun y => y) (fun _ _ _ q => q) (fun _ _ _ q => q) h h' s
    rwa [map_same, map_same] at this
  · exact fun s => like_of_trees (f := fun y => y) (f' := fun y => y) (fun _ _ _ q => q) (fun _ _ _ q => q) h h'
      (by rw [s])

/-- **`x₂` needs no choice at the start, or some run of `x₁` leaves a choice in it.** -/
def Leaves₂ (d : Tm [] Duo) : Prop := (∀ i, readF d true [] [] ≠ .need i) ∨
  ∃ ks v D i, readF d false [] ks = .ok v D [] ∧ readF d true D [] = .need i

theorem leaves_of (P : ID → Option Nat) (h : Leaves₂ d) : Leaves (fields d P) empty := by
  rcases h with h | ⟨ks, v, D, i, h, hi⟩
  · cases e : readF d true [] [] with
    | need i => exact (h i e).elim
    | bad => exact ((readF_like empty.2 (fun _ _ => rfl) []).left e).elim
    | ok v D r => exact .inl ⟨v, askF_leaf (s := empty) e⟩
  · obtain ⟨x, hx, _, rfl⟩ := (askF_sees (d := d) (P := P) false empty).at_end h
    refine .inr ⟨x, hx, fun ⟨w, hw⟩ => ?_⟩
    have := (askF_read hw).2 []
    rw [hi] at this
    cases this

/-- **In one environment nine tests give `y` and `2y`.** The three tests of fields alone hold by themselves. -/
theorem one_env (hl : Leaves₂ d) (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) := by
  obtain ⟨Q, Q', hs⟩ := same_seen d e e'
  have room : ∀ ds ∈ nine, Room [false, true] ds := by
    unfold nine
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact trivial
  have all : ∀ ds ∈ nine, seen (fields d (placeOf d)) Q ds empty = seen (fields d (placeOf d)) Q' ds empty := by
    intro ds hds
    by_cases hr : Dem.res ∈ ds
    · exact (hs ds (room ds hds)).mp (h ds hds hr)
    · have : ds = [.fld false] ∨ ds = [.fld true] ∨ ds = [.fld false, .fld true] := by
        revert ds; decide
      rcases this with rfl | rfl | rfl <;> rfl
  obtain ⟨h₁, h₂⟩ := nine_give (leaves_of _ hl) all
  exact ⟨(hs [.res] trivial).mpr h₁, (hs [.fld true, .res] trivial).mpr h₂⟩

end One

/-! ## The tests of step REP70, and clients -/

section Link

variable {d d' : Tm [] Duo} {e e' : Part}

/-- A bit of the environment and the result, as a bit of the environment and two runs. -/
def up : Leaf (.pair Duo .bit) → Leaf Runs
  | .fst l => .fst l
  | .snd .bit => runAt false

theorem demands_up (g : List (Leaf (.pair Duo .bit))) : ∀ (D : DecisionMap) (ks : List Bool),
    demands (g.map up) (copy (twice d e) 0 []) D ks = demands g (Uses.both d e (sup d false)) D ks := by
  induction g with
  | nil => exact fun _ _ => rfl
  | cons l g ih =>
    intro D ks
    have : demand (up l) (copy (twice d e) 0 []) = demand l (Uses.both d e (sup d false)) := by
      match l with
      | .fst _ => rfl
      | .snd .bit => rfl
    show (demand (up l) _ D ks).bind _ = (demand l _ D ks).bind _
    rw [this]
    refine congrArg _ (funext fun v => funext fun D => funext fun ks => ?_)
    show (demands (g.map up) _ D ks).bind _ = (demands g _ D ks).bind _
    rw [ih]

theorem on_twice (g : List (Leaf (.pair Duo .bit))) (ks : List Bool) :
    LikeLog (placeOf (pack d e)) (placeOf (twice d e)) (demands g (copy (pack d e) 0 []) [] ks)
      (demands (g.map up) (copy (twice d e) 0 []) [] ks) := by
  rw [demands_up]
  have hP : ∀ {i j}, Moves d (sup d false) i j → placeOf (pack d e) i = placeOf (twice d e) j := by
    rintro i j (⟨rfl, hi⟩ | ⟨q, k, rfl, rfl⟩)
    · exact (own_place hi).trans (env_place hi)
    · have hp : placeOf (pack d e) (.prog (q ++ (0 + d.sites + k) :: [])) =
          (pack d e).place .nil 0 (0 + d.sites + k) q.reverse := by
        show (match (q ++ [0 + d.sites + k]).reverse with
          | [] => none
          | k :: rest => (pack d e).place .nil 0 k rest) = _
        rw [List.reverse_append]
        rfl
      refine hp.trans ((Uses.pack_place d e k _).trans ?_)
      have := run_place (d := d) (e := e) (q ++ [0 + k]) false
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      rw [List.append_assoc] at this
      refine Eq.trans ?_ this.symm
      unfold lab
      rw [List.reverse_append]
      rfl
  have start : Renamed d (sup d false) [] [] := ⟨[], fun _ h => (List.not_mem_nil h).elim, rfl, rfl⟩
  have a := (pack_moved (fun i => sup_apart (d := d) false i) e).demands g start ks
  revert a
  cases demands g (copy (pack d e) 0 []) [] ks <;> cases demands g (Uses.both d e (sup d false)) [] ks <;> intro a <;>
    first | exact a.elim | exact hP a | skip
  obtain ⟨rfl, rfl, l, hl, rfl, rfl⟩ := a
  refine ⟨rfl, rfl, ?_⟩
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  show (_, _) = (_, _)
  rw [hP (hl x hx)]

/-- **With one run these are the tests of step REP70.** -/
theorem on_same (g : List (Leaf (.pair Duo .bit))) : On d d' e e' g ↔ Same d d' e e' (g.map up) :=
  ⟨fun h ks => log_trans (log_symm (on_twice g ks)) (log_trans (h ks) (on_twice g ks)),
    fun h ks => log_trans (on_twice g ks) (log_trans (h ks) (log_symm (on_twice g ks)))⟩

/-- Two runs and nothing else. -/
abbrev bothRuns : Tm [.code .bit, .shared Duo] (.pair .bit .bit) := .pair (.call .here) (.call .here)

theorem rerun_place : placeOf (twice d e) = placeOf (.letS d (.letN e bothRuns)) := by
  have inner : ∀ k rest, (twice d e).place .nil 0 k rest = (Tm.letS d (.letN e bothRuns)).place .nil 0 k rest := by
    intro k rest
    by_cases hk : k < 0 + d.sites
    · exact (place_bound _ _ _ rest hk).trans (place_bound _ _ _ rest hk).symm
    · exact (place_body _ _ _ rest hk).trans ((ite_eq_right hk).trans
        (place_body d (.letN e bothRuns) .nil rest hk).symm)
  funext i
  cases i with
  | arg _ _ => rfl
  | prog p =>
    show (match p.reverse with
      | [] => none
      | k :: rest => (twice d e).place .nil 0 k rest) = (match p.reverse with
      | [] => none
      | k :: rest => (Tm.letS d (.letN e bothRuns)).place .nil 0 k rest)
    cases p.reverse with
    | nil => rfl
    | cons k rest => exact inner k rest

/-- **A client of the environment and two runs, as a client that runs the piece at each use.** -/
theorem twice_agree {b : Ty} (d : Tm [] Duo) (e : Part) (t : Tm [.shared Runs] b) :
    Agree (.letS (twice d e) t)
      (.letS d (.letN e (.letS (.pair (.var (.there .here)) bothRuns) (Tm.wk [.code .bit, .shared Duo] t)))) := by
  let u : Tm [.code .bit, .shared Duo] Runs := .pair (.var (.there .here)) bothRuns
  refine agree_of_target ?_ fun k rest => ?_
  · exact (tr_wk kics 0 (.cons (b := .code .bit) _ (.cons (b := .shared Duo) _ .nil)) t
      (.cons (b := .shared Runs) _ .nil) _ _).symm
  · by_cases h₀ : k < 0 + d.sites
    · have h₁ : k < 0 + (twice d e).sites := Nat.lt_of_lt_of_le h₀ (Nat.add_le_add_left (Nat.le_add_right ..) 0)
      exact (place_bound _ _ _ rest h₁).trans ((place_bound _ _ _ rest h₀).trans (place_bound _ _ _ rest h₀).symm)
    · refine Eq.trans ?_ (place_body d (.letN e (.letS u (Tm.wk [.code .bit, .shared Duo] t))) .nil rest h₀).symm
      have same : 0 + (twice d e).sites = 0 + d.sites + u.sites := (Nat.add_assoc ..).symm
      by_cases h₁ : k < 0 + d.sites + u.sites
      · exact (place_bound _ _ _ rest (same ▸ h₁)).trans ((place_body d (.letN e u) .nil rest h₀).trans
          (place_bound u _ _ rest h₁).symm)
      · refine (place_body _ _ _ rest (same ▸ h₁)).trans ?_
        rw [same]
        exact ((place_body u _ _ rest h₁).trans (place_wk (.cons (b := .code .bit) _ (.cons (b := .shared Duo) () .nil))
          t (.cons (b := .shared Runs) () .nil) _ k rest)).symm

/-- To read the pair of the two runs is to ask for one and then for the other. -/
theorem whole_two (ks : List Bool) : demands [runAt false, runAt true] (copy (twice d e) 0 []) [] ks =
    (whole (.pair .bit .bit) (Pair.L.mk (runOf d e (sup d false)) (runOf d e (sup d true))) [] ks).bind fun v D ks =>
      .ok [v.1, v.2] D ks := by
  have hw : whole (.pair .bit .bit) (Pair.L.mk (runOf d e (sup d false)) (runOf d e (sup d true))) [] ks =
      (demand .bit (runOf d e (sup d false)) [] ks).bind fun v D ks =>
        (demand .bit (runOf d e (sup d true)) D ks).bind fun w D ks => .ok (v, w) D ks :=
    whole_pair (a := .bit) (b := .bit) (Pair.L.mk _ _) [] ks (by intro h; cases h)
  refine Eq.trans ?_ (congrArg (Walk.bind · _) hw).symm
  show (demand .bit (runOf d e (sup d false)) [] ks).bind _ = _
  cases demand .bit (runOf d e (sup d false)) [] ks with
  | need i => rfl
  | bad => rfl
  | ok v D r =>
    show ((demand .bit (runOf d e (sup d true)) D r).bind _).bind _ =
      ((demand .bit (runOf d e (sup d true)) D r).bind _).bind _
    cases demand .bit (runOf d e (sup d true)) D r <;> rfl

/-- **The test with two runs, as a client that runs the piece at each use.** -/
theorem rerun_agree : Agree (.letS d (.letN e bothRuns)) (.letS d' (.letN e' bothRuns)) ↔
    Same d d' e e' [runAt false, runAt true] := by
  refine forall_congr' fun ks => (outcome_iff (run_log (.letS d (.letN e bothRuns)) 0 ks)
    (run_log (.letS d' (.letN e' bothRuns)) 0 ks)).trans ?_
  rw [whole_two, whole_two, rerun_place, rerun_place]
  show LikeLog _ _ (whole (.pair .bit .bit) (Pair.L.mk (runOf d e (sup d false)) (runOf d e (sup d true))) [] ks)
    (whole (.pair .bit .bit) (Pair.L.mk (runOf d' e' (sup d' false)) (runOf d' e' (sup d' true))) [] ks) ↔ _
  cases whole (.pair .bit .bit) (Pair.L.mk (runOf d e (sup d false)) (runOf d e (sup d true))) [] ks <;>
    cases whole (.pair .bit .bit) (Pair.L.mk (runOf d' e' (sup d' false)) (runOf d' e' (sup d' true))) [] ks <;>
    first | exact Iff.rfl | skip
  rename_i v D r v' D' r'
  obtain ⟨a, b⟩ := v
  obtain ⟨a', b'⟩ := v'
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, by cases h₂; rfl, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, by cases h₂; rfl, h₃⟩⟩

end Link

end Cleap.Trace.Obs.FieldsEnv.Nine
