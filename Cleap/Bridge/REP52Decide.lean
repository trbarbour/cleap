import Cleap.Bridge.REP52Reruns

/-!
# Cleap.Bridge.REP52Decide: two tests decide a piece of one bit (step REP52)

doc/TASK-LEAN-AFTER-726.md; doc/DESIGN.md D24, D33, Q22. The programs of the two tests, and what follows for all
clients.

* `Sees`: what a client shows is the reading of the bits that it asks for, with the places of the program that runs the
  piece twice. So all the tests can be compared in one numbering.
* **`two_tests`**: for an environment `x` of one bit and a piece that gives a bit, the test that runs the piece twice
  and the test that asks for the result and then for `x` decide **every client**, whether it shares the result or runs
  the piece at each use.
-/

namespace Cleap.Trace.Obs.Reruns

open KicsLean
open FieldsEnv Uses
open PairEnv (beside_refl)

section Programs

variable (d : Tm [] .bit) (e : Tm [.shared .bit] .bit)

/-- `let x := d; let code y := e; t`. -/
abbrev calls {b : Ty} (t : Tm [.code .bit, .shared .bit] b) : Tm [] b := .letS d (.letN e t)

/-- One run; one run and then `x`; `x` and then a run. -/
abbrev runY : Tm [.code .bit, .shared .bit] .bit := .call .here
abbrev runYX : Tm [.code .bit, .shared .bit] (.pair .bit .bit) := .pair (.call .here) (.var (.there .here))
abbrev runXY : Tm [.code .bit, .shared .bit] (.pair .bit .bit) := .pair (.var (.there .here)) (.call .here)

/-- The supplies of the first call and of the second. -/
abbrev at₁ : Supply := [0 + d.sites]
abbrev at₂ : Supply := [0 + d.sites + 1]

/-- The places, in the program that runs the piece twice. -/
abbrev places : ID → Option Nat := placeOf (calls d e rerun)

variable {d e}

theorem apart : Apart d (at₁ d) (at₂ d) := by
  have env : ∀ m, 0 + d.sites ≤ m → ∀ i, Under [m] i → ¬ OfEnv d i := by
    rintro m hm _ ⟨q, k, rfl⟩ ⟨q', k', h, _, hk⟩
    have := (prog_inj (q := q ++ [k]) (s := []) (List.append_assoc q [k] [m] ▸ h)).2
    exact Nat.not_lt.mpr hm (this ▸ hk)
  refine ⟨env _ (Nat.le_refl _), env _ (Nat.le_succ _), ?_⟩
  rintro _ ⟨q, k, rfl⟩ ⟨q', k', h⟩
  have := (prog_inj (q := q ++ [k]) (q' := q' ++ [k']) (s := [])
    (by rw [List.append_assoc, List.append_assoc]; exact h)).2
  exact Nat.succ_ne_self _ this.symm

/-- The places of the environment are the same for every client. -/
theorem env_place {b : Ty} (t : Tm [.code .bit, .shared .bit] b) {i : ID} (hi : OfEnv d i) :
    placeOf (calls d e t) i = places d e i := by
  obtain ⟨q, k, rfl, h₀, hk⟩ := hi
  exact ((placeOf_placed (calls d e t)).bound k h₀ hk q).trans
    ((placeOf_placed (calls d e rerun)).bound k h₀ hk q).symm

/-- The place of a choice in a call. -/
theorem call_place {b : Ty} (t : Tm [.code .bit, .shared .bit] b) (m k : Nat) (q : List Nat) (hm : 0 + d.sites ≤ m) :
    placeOf (calls d e t) (.prog (q ++ k :: [m])) = t.place (.cons (b := .code .bit)
      (fun k rest => e.place (.cons (b := .shared .bit) () .nil) 0 k rest) (.cons (b := .shared .bit) () .nil))
        (0 + d.sites) m (k :: q.reverse) := by
  have : placeOf (calls d e t) (.prog (q ++ k :: [m])) = (calls d e t).place .nil 0 m (k :: q.reverse) := by
    show (match (q ++ k :: [m]).reverse with
      | [] => none
      | k :: rest => (calls d e t).place .nil 0 k rest) = _
    rw [List.reverse_append]
    rfl
  exact this.trans (place_body _ _ _ _ (Nat.not_lt.mpr hm))

theorem place₁ (k : Nat) (q : List Nat) : places d e (.prog (q ++ k :: at₁ d)) =
    e.place (.cons (b := .shared .bit) () .nil) 0 k q.reverse :=
  (call_place rerun _ k q (Nat.le_refl _)).trans ((ite_eq_left (Nat.lt_succ_self _)).trans (ite_eq_left rfl))
theorem place₂ (k : Nat) (q : List Nat) : places d e (.prog (q ++ k :: at₂ d)) =
    e.place (.cons (b := .shared .bit) () .nil) 0 k q.reverse :=
  (call_place rerun _ k q (Nat.le_succ _)).trans ((ite_eq_right (Nat.lt_irrefl _)).trans (ite_eq_left rfl))

/-- What a client shows is a reading of `y`, with the places of the program that runs the piece twice. -/
def Sees {b : Ty} (d : Tm [] .bit) (e : Tm [.shared .bit] .bit) (t : Tm [.code .bit, .shared .bit] b) (y : L b) :
    Prop :=
  ∀ ks, Same (places d e) (Log (places d e)) (run (calls d e t) ks) (whole b y [] ks)

/-- **Only the choices that are met matter.** -/
theorem sees_of {b : Ty} (t : Tm [.code .bit, .shared .bit] b) {y : L b} (hy : target (calls d e t) 0 = y)
    (hs : SimVal (fun i j => i = j ∧ Near d (at₁ d) i) (Beside (Near d (at₁ d)) [] []) b y y)
    (hP : ∀ k q, placeOf (calls d e t) (.prog (q ++ k :: at₁ d)) =
      e.place (.cons (b := .shared .bit) () .nil) 0 k q.reverse) : Sees d e t y := fun ks => by
  have h := run_log (calls d e t) 0 ks
  rw [hy] at h
  have hw := hs.whole (beside_refl ..) ks
  have hP : ∀ i, Near d (at₁ d) i → placeOf (calls d e t) i = places d e i := by
    rintro i (hi | ⟨q, k, rfl⟩)
    · exact env_place t hi
    · exact (hP k q).trans (place₁ k q).symm
  revert h hw
  cases run (calls d e t) ks <;> cases whole b y [] ks <;> intro h hw <;> first | exact h.elim | skip
  · obtain ⟨hv, hk, hl⟩ := h
    obtain ⟨_, _, l, hD, _, _, hR⟩ := hw
    rw [List.append_nil] at hD
    subst hD
    refine ⟨hv, hk, hl.trans (List.map_congr_left fun x hx => ?_)⟩
    show (_, _) = (_, _)
    rw [hP _ (hR x hx)]
  · exact (hP _ hw.2).symm.trans h

theorem both_start : SimVal (fun i j => i = j ∧ Near d (at₁ d) i) (Beside (Near d (at₁ d)) [] [])
    (.pair .bit .bit) (Uses.both d e (at₁ d)) (Uses.both d e (at₁ d)) := both_local two_nil fun _ _ => rfl

theorem sees_y : Sees d e runY (runOf d e (at₁ d)) :=
  sees_of runY rfl (fun l => both_start (e := e) (.snd l)) fun k q =>
    (call_place _ _ k q (Nat.le_refl _)).trans (ite_eq_left rfl)
theorem sees_yx : Sees d e runYX (Pair.L.mk (runOf d e (at₁ d)) (envOf d)) :=
  sees_of runYX rfl (.pair (fun l => both_start (e := e) (.snd l)) fun l => both_start (e := e) (.fst l)) fun k q =>
    (call_place _ _ k q (Nat.le_refl _)).trans ((ite_eq_left (Nat.lt_succ_self _)).trans (ite_eq_left rfl))
theorem sees_xy : Sees d e runXY (Pair.L.mk (envOf d) (runOf d e (at₁ d))) :=
  sees_of runXY rfl (.pair (fun l => both_start (e := e) (.fst l)) fun l => both_start (e := e) (.snd l)) fun k q =>
    (call_place _ _ k q (Nat.le_refl _)).trans ((ite_eq_right (Nat.lt_irrefl _)).trans (ite_eq_left rfl))
theorem sees_yy : Sees d e rerun (Pair.L.mk (runOf d e (at₁ d)) (runOf d e (at₂ d))) := run_log (calls d e rerun) 0

/-- To read a pair is to ask for one bit and then for the other. -/
theorem whole_demands {x y : L .bit} {P P' : ID → Option Nat} {x' y' : L .bit} (ks : List Bool)
    {z z' : L Trio} {l m : Leaf Trio}
    (hl : demand l z = demand .bit x) (hm : demand m z = demand .bit y) (hl' : demand l z' = demand .bit x')
    (hm' : demand m z' = demand .bit y') :
    LikeLog P P' (whole (.pair .bit .bit) (Pair.L.mk x y) [] ks) (whole (.pair .bit .bit) (Pair.L.mk x' y') [] ks) ↔
      LikeLog P P' (demands [l, m] z [] ks) (demands [l, m] z' [] ks) := by
  have key : ∀ {x y : L .bit} {z : L Trio}, demand l z = demand .bit x → demand m z = demand .bit y →
      demands [l, m] z [] ks = (whole (.pair .bit .bit) (Pair.L.mk x y) [] ks).bind fun v D ks =>
          .ok [v.1, v.2] D ks := by
    intro x y z hl hm
    have hw : whole (.pair .bit .bit) (Pair.L.mk x y) [] ks = (demand .bit x [] ks).bind fun v D ks =>
        (demand .bit y D ks).bind fun w D ks => .ok (v, w) D ks :=
      whole_pair (a := .bit) (b := .bit) (Pair.L.mk x y) [] ks (by intro h; cases h)
    refine Eq.trans ?_ (congrArg (Walk.bind · _) hw).symm
    show (demand l z [] ks).bind _ = _
    rw [hl]
    cases demand .bit x [] ks with
    | need i => rfl
    | bad => rfl
    | ok v D r =>
      show ((demand m z D r).bind _).bind _ = ((demand .bit y D r).bind _).bind _
      rw [hm]
      cases demand .bit y D r <;> rfl
  rw [key hl hm, key hl' hm']
  cases whole (.pair .bit .bit) (Pair.L.mk x y) [] ks <;> cases whole (.pair .bit .bit) (Pair.L.mk x' y') [] ks <;>
    first | exact Iff.rfl | skip
  rename_i v D r v' D' r'
  obtain ⟨a, b⟩ := v
  obtain ⟨a', b'⟩ := v'
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, by cases h₂; rfl, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, by cases h₂; rfl, h₃⟩⟩

/-- The two calls are of one piece. -/
theorem one_piece (g : List (Leaf (.pair .bit .bit))) (ks : List Bool) :
    LikeLog (places d e) (places d e) (demands g (Uses.both d e (at₁ d)) [] ks)
      (demands g (Uses.both d e (at₂ d)) [] ks) := by
  have start : ∀ s, Renamed d s [] [] := fun _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, rfl, rfl⟩
  have go : ∀ {s}, (∀ i, Under s i → ¬ OfEnv d i) → (∀ k q, places d e (.prog (q ++ k :: s)) =
      e.place (.cons (b := .shared .bit) () .nil) 0 k q.reverse) →
      LikeLog (placeOf (pack d e)) (places d e) (demands g (copy (pack d e) 0 []) [] ks)
        (demands g (Uses.both d e s) [] ks) := by
    intro s hs hP
    have hP : ∀ {i j}, Moves d s i j → placeOf (pack d e) i = places d e j := by
      rintro i j (⟨rfl, q, k, rfl, h₀, hk⟩ | ⟨q, k, rfl, rfl⟩)
      · exact ((placeOf_placed (pack d e)).bound k h₀ hk q).trans
          ((placeOf_placed (calls d e rerun)).bound k h₀ hk q).symm
      · have hp : placeOf (pack d e) (.prog (q ++ (0 + d.sites + k) :: [])) =
            (pack d e).place .nil 0 (0 + d.sites + k) q.reverse := by
          show (match (q ++ [0 + d.sites + k]).reverse with
            | [] => none
            | k :: rest => (pack d e).place .nil 0 k rest) = _
          rw [List.reverse_append]
          rfl
        exact hp.trans ((pack_place d e k _).trans (hP _ q).symm)
    have a := (pack_moved hs e).demands g (start s) ks
    revert a
    cases demands g (copy (pack d e) 0 []) [] ks <;> cases demands g (Uses.both d e s) [] ks <;> intro a <;>
      first | exact a.elim | exact hP a | skip
    obtain ⟨rfl, rfl, l, hl, rfl, rfl⟩ := a
    refine ⟨rfl, rfl, ?_⟩
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    show (_, _) = (_, _)
    rw [hP (hl x hx)]
  exact log_trans (log_symm (go apart.env₁ place₁)) (go apart.env₂ place₂)

end Programs

section Main

variable {d : Tm [] .bit} {e e' : Tm [.shared .bit] .bit}

/-- Two clients of the same calls with the same translation and the same places. -/
theorem calls_agree {b : Ty} {t t' : Tm [.code .bit, .shared .bit] b}
    (h : target (calls d e t) 0 = target (calls d e t') 0)
    (hP : ∀ π k rest, ¬ k < 0 + d.sites → t.place π (0 + d.sites) k rest = t'.place π (0 + d.sites) k rest) :
    Agree (calls d e t) (calls d e t') := agree_of_target h fun k rest => by
  by_cases hk : k < 0 + d.sites
  · exact (place_bound _ _ _ rest hk).trans (place_bound _ _ _ rest hk).symm
  · exact (place_body d (.letN e t) .nil rest hk).trans
      ((hP _ k rest hk).trans (place_body d (.letN e t') .nil rest hk).symm)

/-- `let p := (x, y()); t`, the client of step REP18 that shares one run. -/
abbrev once {b : Ty} (t : Tm [.shared (.pair .bit .bit)] b) : Tm [.code .bit, .shared .bit] b :=
  .letS runXY (Tm.wk [.code .bit, .shared .bit] t)

/-- Its choices are those of the one call. -/
theorem once_place {b : Ty} {t : Tm [.shared (.pair .bit .bit)] b}
    (ht : ∀ π n k rest, (Tm.wk [.code .bit, .shared .bit] t).place π n k rest = none)
    (π : Row PlaceName [.code .bit, .shared .bit]) (n k : Nat) (rest : List Nat) (hk : ¬ k < n) :
    (once t).place π n k rest = runY.place π n k rest := by
  by_cases h : k < n + runXY.sites
  · exact (place_bound _ _ _ rest h).trans (ite_eq_right hk)
  · refine (place_body _ _ _ rest h).trans ((ht _ _ _ _).trans ?_)
    exact (ite_eq_right fun e : k = n => h (e ▸ Nat.lt_succ_self k)).symm

/-- **A client that shares the result, and one that runs the piece once.** -/
theorem shared_y : Agree (.letS d (.letS e askY)) (calls d e runY) :=
  (pack_snd d e).symm.trans ((packed_agree d e (.snd thePair)).trans ((shared_once d e (.snd thePair)).trans
    (calls_agree rfl fun π k rest hk => once_place (fun _ _ _ _ => rfl) π _ k rest hk)))
theorem shared_yx : Agree (.letS d (.letS e askYX)) (calls d e runYX) :=
  (pack_backward d e).symm.trans ((packed_agree d e backward).trans ((shared_once d e backward).trans
    (calls_agree rfl fun π k rest hk => (once_place (t := backward) (fun _ _ _ _ => ite_self _) π _ k rest hk).trans (by
      by_cases h : k < 0 + d.sites + 1
      · exact (ite_eq_left h).symm
      · exact (ite_eq_right fun e : k = 0 + d.sites => h (e ▸ Nat.lt_succ_self k)).trans (ite_eq_right h).symm))))
theorem shared_xy : Agree (.letS d (.letS e askXY)) (calls d e runXY) :=
  (pack_forward d e).symm.trans ((packed_agree d e forward).trans ((shared_once d e forward).trans
    (calls_agree rfl fun π k rest hk =>
      (once_place (t := forward) (fun _ _ _ _ => ite_self _) π _ k rest hk).trans (ite_eq_right hk).symm)))

/-- **The two tests imply the other two.** -/
theorem runs_of (hyx : Agree (calls d e runYX) (calls d e' runYX)) (hyy : Agree (calls d e rerun) (calls d e' rerun)) :
    Agree (calls d e runY) (calls d e' runY) ∧ Agree (calls d e runXY) (calls d e' runXY) := by
  have T : Tests d e e' (at₁ d) (at₂ d) (places d e) (places d e') := {
    apart := apart
    one := one_piece
    one' := one_piece
    yx := fun ks => (whole_demands ks rfl rfl rfl rfl).mp ((outcome_iff (sees_yx ks) (sees_yx ks)).mp (hyx ks))
    yy := fun ks => (whole_demands ks rfl rfl rfl rfl).mp ((outcome_iff (sees_yy ks) (sees_yy ks)).mp (hyy ks)) }
  refine ⟨fun ks => (outcome_iff (sees_y ks) (sees_y ks)).mpr (T.y ks), fun ks =>
    (outcome_iff (sees_xy ks) (sees_xy ks)).mpr ((whole_demands ks rfl rfl rfl rfl).mpr (T.xy ?_ ks))⟩
  exact fun i hi => by
    obtain ⟨q, k, rfl, h₀, hk⟩ := hi
    exact ((placeOf_placed (calls d e rerun)).bound k h₀ hk q).trans
      ((placeOf_placed (calls d e' rerun)).bound k h₀ hk q).symm

/-- **Two tests decide a piece of one bit in an environment of one bit**: run it twice; and ask for the result, then for
`x`. If two pieces pass both, no client of either kind tells them apart. -/
theorem two_tests : (Agree (calls d e rerun) (calls d e' rerun) ∧
      Agree (.letS d (.letS e askYX)) (.letS d (.letS e' askYX))) ↔
    (∀ {b : Ty} (t : Tm [.shared .bit, .shared .bit] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t))) ∧
    ∀ {b : Ty} (t : Tm [.code .bit, .shared .bit] b), Agree (calls d e t) (calls d e' t) := by
  constructor
  · rintro ⟨hyy, hyx⟩
    obtain ⟨hy, hxy⟩ := runs_of (shared_yx.symm.trans (hyx.trans shared_yx)) hyy
    have all : ∀ {b : Ty} (t : Tm [.shared .bit, .shared .bit] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
      fun t => fixed_bits_iff.mp
          ⟨shared_y.trans (hy.trans shared_y.symm), shared_xy.trans (hxy.trans shared_xy.symm), hyx⟩ t
    exact ⟨all, uses_iff.mp all⟩
  · exact fun h => ⟨h.2 _, h.1 _⟩

end Main

end Cleap.Trace.Obs.Reruns
