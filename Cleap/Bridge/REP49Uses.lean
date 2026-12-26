import Cleap.Bridge.REP49Pad

/-!
# Cleap.Bridge.REP49Uses: a piece run again, with another environment on each side (step REP49)

doc/TASK-LEAN-AFTER-726.md; doc/DESIGN.md D24, D33, Q22. Step REP42 compares two pieces in one shared environment. Here
each piece has its own: `let x := d; …` with `e`, against `let x := d'; …` with `e'`. The client sees `x` and the
result.

* **`envs_iff`**: the clients that share the result and those that run the piece at each use tell the same couples
  `(d, e)`, `(d', e')` apart. This holds for `x` and a result of any type.
* **`envs_tests`**: finitely many tests decide. **`envs_bits_iff`**: for one bit beside one bit, four tests decide.

The proof is that of step REP42 with two changes. The environments are taken to use equally many numbers (`pad`), so
that the client has the same numbers in both programs. And nothing is assumed of the places in the environment: that
the two environments are alike at the start is what the clients say that ask for `x` alone (`env_start`).
-/

namespace Cleap.Trace.Obs.Uses

open KicsLean
open PairEnv (beside_refl)

/-! ## Two programs, run by run -/

section Kept

variable {a c : Ty} (d d' : Tm [] c) (e e' : Tm [.shared c] a) (P P' : ID → Option Nat) (Inst : Supply → Prop)
  (Own : ID → Prop)

/-- What the proof needs of the numbering: the environments, the runs and the client have their choices apart, and the
client's choices have the same places. -/
structure World₂ : Prop where
  inst : ∀ {i s s'}, Inst s → Inst s' → Under s i → Under s' i → s = s'
  env : ∀ {i s}, Inst s → Under s i → ¬ OfEnv d i
  env' : ∀ {i s}, Inst s → Under s i → ¬ OfEnv d' i
  ownEnv : ∀ {i}, Own i → ¬ OfEnv d i
  ownEnv' : ∀ {i}, Own i → ¬ OfEnv d' i
  own : ∀ {i s}, Own i → Inst s → ¬ Under s i
  ownPlace : ∀ i, Own i → P i = P' i

/-- **What two programs keep in common**, whatever has been asked of them: the same events, the same decisions of the
client, and for each run, done or still to come, the environment and the run are alike. -/
structure Kept₂ (D E : DecisionMap) : Prop where
  two : TwoMap D
  two' : TwoMap E
  log : D.map (decisionView P) = E.map (decisionView P')
  look : LookOn Own D E
  env : Alike P P' (envOf d) (envOf d') D E
  runs : ∀ s, Inst s → Alike P P' (both d e s) (both d' e' s) D E

variable {d d' e e' P P' Inst Own}

theorem World₂.near (hW : World₂ d d' P P' Inst Own) {i : ID} (hi : Own i) {s : Supply} (hs : Inst s) :
    ¬ Near d s i ∧ ¬ Near d' s i :=
  ⟨fun h => h.elim (hW.ownEnv hi) (hW.own hi hs), fun h => h.elim (hW.ownEnv' hi) (hW.own hi hs)⟩

theorem Kept₂.free (hW : World₂ d d' P P' Inst Own) {i : ID} (hi : Own i) :
    Free (fun i j => P i = P' j) (Kept₂ d d' e e' P P' Inst Own) i := by
  refine ⟨hW.ownPlace i hi, fun h => h.look i hi, fun h hd => two_look h.two hd, fun {D E} h _ k =>
    ⟨h.two.cons i k, h.two'.cons i k, ?_, h.look.cons _, ?_, fun s hs => ?_⟩⟩
  · show (P i, _) :: D.map _ = (P' i, _) :: E.map _
    rw [hW.ownPlace i hi, h.log]
  · exact ((env_cons (hW.ownEnv hi) h.two k).symm.trans h.env).trans (env_cons (hW.ownEnv' hi) h.two' k)
  · have out : ∀ {d : Tm [] c}, ¬ Near d s i → ∀ D : DecisionMap, LookOn (Near d s) D ((i, dec k) :: D) :=
      fun hn D j hj => (Grows.lookup_cons_ne (fun hij => hn (by cases hij; exact hj)) _ _).symm
    exact ((both_same (fun _ _ => rfl) h.two (out (hW.near hi hs).1 D)).symm.trans (h.runs s hs)).trans
      (both_same (fun _ _ => rfl) h.two' (out (hW.near hi hs).2 E))

/-- The client asks for a field of the environment. -/
theorem Kept₂.sim_env (hW : World₂ d d' P P' Inst Own) :
    SimVal (fun i j => P i = P' j) (Kept₂ d d' e e' P P' Inst Own) c (envOf d) (envOf d') := fun l D E h ks => by
  have h₁ := h.env.one l ks
  have h₂ := fun s hs => (h.runs s hs).one (.fst l) ks
  change ∀ s, Inst s → Like _ _ (demand l (envOf d) D ks) (demand l (envOf d') E ks) at h₂
  cases hr : demand l (envOf d) D ks <;> cases hr' : demand l (envOf d') E ks <;> rw [hr, hr'] at h₁ <;>
    first | exact h₁.elim | exact h₁ | skip
  rw [hr, hr'] at h₂
  obtain ⟨hk, hv, hN, hA⟩ := h₁
  obtain ⟨n, rfl, hn, hR⟩ := adds_of_sim (copy_local d 0 [] h.two fun _ _ => rfl) hr
  obtain ⟨m, rfl, hm, hR'⟩ := adds_of_sim (copy_local d' 0 [] h.two' fun _ _ => rfl) hr'
  refine ⟨hk, hv, two_append hn h.two, two_append hm h.two', hN.log h.log, fun i hi => ?_, hA,
    fun s hs => (h₂ s hs).2.2.2⟩
  exact (LookOn.outside (R := Own) (fun x hx hu => hW.ownEnv hu (hR x hx)) i hi).trans ((h.look i hi).trans
    (LookOn.outside (R := Own) (fun x hx hu => hW.ownEnv' hu (hR' x hx)) i hi).symm)

/-- **The client runs the piece**, for the first time or again. -/
theorem Kept₂.sim_run (hW : World₂ d d' P P' Inst Own) {s : Supply} (hs : Inst s) :
    SimVal (fun i j => P i = P' j) (Kept₂ d d' e e' P P' Inst Own) a (runOf d e s) (runOf d' e' s) :=
    fun l D E h ks => by
  have h₁ := (h.runs s hs).one (.snd l) ks
  change Like _ _ (demand l (runOf d e s) D ks) (demand l (runOf d' e' s) E ks) at h₁
  cases hr : demand l (runOf d e s) D ks <;> cases hr' : demand l (runOf d' e' s) E ks <;> rw [hr, hr'] at h₁ <;>
    first | exact h₁.elim | exact h₁ | skip
  obtain ⟨hk, hv, hN, hA⟩ := h₁
  obtain ⟨n, rfl, hn, hR⟩ := adds_of_sim (x := both d e s) (l := .snd l) (both_local h.two fun _ _ => rfl) hr
  obtain ⟨m, rfl, hm, hR'⟩ := adds_of_sim (x := both d' e' s) (l := .snd l) (both_local h.two' fun _ _ => rfl) hr'
  refine ⟨hk, hv, two_append hn h.two, two_append hm h.two', hN.log h.log, fun i hi => ?_, hA.fst, fun s' hs' => ?_⟩
  · exact (LookOn.outside (R := Own) (fun x hx hu => (hW.near hu hs).1 (hR x hx)) i hi).trans ((h.look i hi).trans
      (LookOn.outside (R := Own) (fun x hx hu => (hW.near hu hs).2 (hR' x hx)) i hi).symm)
  by_cases hss : s' = s
  · subst hss
    exact hA
  -- The fields that the first piece has asked for, asked for by a client, in both environments.
  obtain ⟨g, u, vs, D₁, hg, hD₁⟩ := run_reach (fun _ hi => hW.env hs hi) h.two hr
  have h₂ := (h.runs s' hs').next (g.map .fst) u
  rw [demands_fst, demands_fst, hg] at h₂
  cases hg' : demands g (envOf d') E u with
  | need i => rw [hg'] at h₂; exact h₂.elim
  | bad => rw [hg'] at h₂; exact h₂.elim
  | ok vs' E₁ r' =>
    rw [hg'] at h₂
    obtain ⟨rfl, rfl, _, hA₁⟩ := h₂
    have far : ∀ i, Under s' i → ¬ Near d s i := fun i hi hn =>
      hn.elim (hW.env hs' hi) fun hn => hss (hW.inst hs' hs hi hn)
    have far' : ∀ i, Under s' i → ¬ Near d' s i := fun i hi hn =>
      hn.elim (hW.env' hs' hi) fun hn => hss (hW.inst hs' hs hi hn)
    -- Demands of an environment decide nothing in the run at `s'`.
    have only : ∀ {d : Tm [] c}, (∀ i, Under s' i → ¬ OfEnv d i) → ∀ {D D₁ : DecisionMap} {vs : List Bool},
        TwoMap D → demands g (envOf d) D u = .ok vs D₁ [] → TwoMap D₁ ∧ LookOn (Under s') D₁ D := by
      intro d hd D D₁ vs hT hg
      have hl := (copy_local d 0 [] hT (fun _ _ => rfl)).demands g (beside_refl _ D D) u
      change Like _ _ (demands g (envOf d) D u) (demands g (envOf d) D u) at hl
      rw [hg] at hl
      obtain ⟨_, _, p, rfl, _, hp, hR⟩ := hl
      exact ⟨two_append hp hT, LookOn.outside fun x hx hu => hd _ hu (hR x hx)⟩
    obtain ⟨_, look₁⟩ := only (fun _ hi => hW.env hs' hi) h.two hg
    obtain ⟨two₁, look₂⟩ := only (fun _ hi => hW.env' hs' hi) h.two' hg'
    have start : Alike P P (both d e s') (both d e s') (n ++ D) D₁ :=
      both_same (fun _ _ => rfl) (two_append hn h.two) fun i hi => hi.elim (hD₁ i) fun hi =>
        (LookOn.outside (R := Under s') (fun x hx hu => far _ hu (hR x hx)) i hi).trans (look₁ i hi).symm
    have mid := start.trans hA₁
    refine mid.trans (both_env (fun _ hi => hW.env' hs' hi) two₁ (two_append hm h.two') (mid.fst.symm.trans hA.fst)
      fun i hi => (look₂ i hi).trans
        (LookOn.outside (R := Under s') (fun x hx hu => far' _ hu (hR' x hx)) i hi).symm)

end Kept

/-! ## The start -/

section Start

variable {a c : Ty} {d d' : Tm [] c} {e e' : Tm [.shared c] a} {P P' : ID → Option Nat} {s : Supply}

/-- `alike_start` of step REP42, for two environments: **what the clients of the shared pair say of a run at `s`.** -/
theorem alike_start₂ (hs : ∀ i, Under s i → ¬ OfEnv d i) (hs' : ∀ i, Under s i → ¬ OfEnv d' i)
    (hP : ∀ {i j}, Moves d s i j → placeOf (pack d e) i = P j)
    (hP' : ∀ {i j}, Moves d' s i j → placeOf (pack d' e') i = P' j)
    (h : ∀ {b : Ty} (t : Tm [.shared (.pair c a)] b), Agree (.letS (pack d e) t) (.letS (pack d' e') t)) :
    Alike P P' (both d e s) (both d' e' s) [] [] := fun g ks => by
  cases g with
  | nil => exact ⟨rfl, rfl, [], [], rfl, rfl, rfl⟩
  | cons l ls =>
    have T := demands_of_test (h (tup l ls)) 0 (placeOf_placed _) (placeOf_placed _) ks
    have start : ∀ d : Tm [] c, Renamed d s [] [] := fun _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, rfl, rfl⟩
    have h₁ := (pack_moved hs e).demands (l :: ls) (start d) ks
    have h₂ := (pack_moved hs' e').demands (l :: ls) (start d') ks
    change LikeLog _ _ (demands (l :: ls) (copy (pack d e) 0 []) [] ks)
      (demands (l :: ls) (copy (pack d' e') 0 []) [] ks) at T
    revert h₁ h₂ T
    cases demands (l :: ls) (copy (pack d e) 0 []) [] ks <;> cases demands (l :: ls) (copy (pack d' e') 0 []) [] ks <;>
      cases demands (l :: ls) (both d e s) [] ks <;> cases demands (l :: ls) (both d' e' s) [] ks <;> intro h₁ h₂ T <;>
      first | exact T.elim | exact h₁.elim | exact h₂.elim | skip
    · obtain ⟨rfl, rfl, hT⟩ := T
      obtain ⟨rfl, rfl, r₁⟩ := h₁
      obtain ⟨rfl, rfl, r₂⟩ := h₂
      exact ⟨rfl, rfl, _, _, (List.append_nil _).symm, (List.append_nil _).symm,
        (Renaming.log (J := Moves d s) hP r₁).symm.trans (hT.trans (Renaming.log (J := Moves d' s) hP' r₂))⟩
    · exact (hP h₁).symm.trans (Eq.trans T (hP' h₂))

/-- **What the clients that ask for `x` alone say of the two environments.** -/
theorem env_start (hP : ∀ i, OfEnv d i → placeOf (pack d e) i = P i)
    (hP' : ∀ i, OfEnv d' i → placeOf (pack d' e') i = P' i)
    (h : ∀ {b : Ty} (t : Tm [.shared (.pair c a)] b), Agree (.letS (pack d e) t) (.letS (pack d' e') t)) :
    Alike P P' (envOf d) (envOf d') [] [] := fun g ks => by
  cases g with
  | nil => exact ⟨rfl, rfl, [], [], rfl, rfl, rfl⟩
  | cons l ls =>
    have hN : TwoMap [] := fun _ h => (List.not_mem_nil h).elim
    have T := demands_of_test (h (tup (.fst l) (ls.map .fst))) 0 (placeOf_placed _) (placeOf_placed _) ks
    have fst_ : ∀ (d : Tm [] c) (e : Tm [.shared c] a), demands ((l :: ls).map .fst) (copy (pack d e) 0 []) [] ks =
        demands (l :: ls) (envOf d) [] ks := fun d e => demands_fst (envOf d) (result d e) (l :: ls) [] ks
    change LikeLog _ _ (demands ((l :: ls).map .fst) (copy (pack d e) 0 []) [] ks)
      (demands ((l :: ls).map .fst) (copy (pack d' e') 0 []) [] ks) at T
    rw [fst_, fst_] at T
    have h₁ := (copy_local d 0 [] hN (E₀ := []) (fun _ _ => rfl)).demands (l :: ls) (beside_refl _ [] []) ks
    have h₂ := (copy_local d' 0 [] hN (E₀ := []) (fun _ _ => rfl)).demands (l :: ls) (beside_refl _ [] []) ks
    change Like _ _ (demands (l :: ls) (envOf d) [] ks) (demands (l :: ls) (envOf d) [] ks) at h₁
    change Like _ _ (demands (l :: ls) (envOf d') [] ks) (demands (l :: ls) (envOf d') [] ks) at h₂
    have view : ∀ {R : ID → Prop} {Q Q' : ID → Option Nat}, (∀ i, R i → Q i = Q' i) → ∀ {n : DecisionMap},
        (∀ x ∈ n, R x.1) → n.map (decisionView Q) = n.map (decisionView Q') := fun {_ _ _} hQ {n} hn =>
      List.map_congr_left fun x hx => by
        show (_, _) = (_, _)
        rw [hQ _ (hn x hx)]
    revert h₁ h₂ T
    cases demands (l :: ls) (envOf d) [] ks <;> cases demands (l :: ls) (envOf d') [] ks <;> intro T h₁ h₂ <;>
      first | exact T.elim | exact h₁.elim | skip
    · obtain ⟨rfl, rfl, hT⟩ := T
      obtain ⟨_, _, n, rfl, _, _, hn⟩ := h₁
      obtain ⟨_, _, m, rfl, _, _, hm⟩ := h₂
      rw [List.append_nil, List.append_nil] at hT
      exact ⟨rfl, rfl, n, m, rfl, rfl, (view hP hn).symm.trans (hT.trans (view hP' hm))⟩
    · exact (hP _ h₁.2).symm.trans (Eq.trans T (hP' _ h₂.2))

end Start

/-! ## The theorem -/

section Uses

variable {a c : Ty} {d d' : Tm [] c} {e e' : Tm [.shared c] a}

/-- Every client that runs the piece at each use, if the two environments use equally many numbers. -/
theorem code_envs₂ (hd : d.sites = d'.sites)
    (h : ∀ {b : Ty} (t : Tm [.shared (.pair c a)] b), Agree (.letS (pack d e) t) (.letS (pack d' e') t))
    {b : Ty} (t : Tm [.code a, .shared c] b) : Agree (.letS d (.letN e t)) (.letS d' (.letN e' t)) := by
  intro ks
  let p : Tm [] c → Tm [.shared c] a → Tm [] b := fun d e => .letS d (.letN e t)
  let row : (Nat → List Nat → Option Nat) → Row PlaceName [.code a, .shared c] := fun g =>
    .cons (b := .code a) g (.cons (b := .shared c) () .nil)
  let F : (Nat → List Nat → Option Nat) → ID → Option Nat := fun g => placeFrom t (row g) (0 + d.sites)
  let g₁ : Tm [.shared c] a → Nat → List Nat → Option Nat := fun e m rest =>
    e.place (.cons (b := .shared c) () .nil) 0 m rest
  -- A run has no place in the first of these, and tells how deep it is in the second.
  let Inst : Supply → Prop := fun s => ∀ (m : Nat) (q : List Nat),
    F (fun _ _ => none) (.prog (q ++ m :: s)) = none ∧
    F (fun _ rest => some rest.length) (.prog (q ++ m :: s)) = some q.reverse.length ∧
    placeOf (p d e) (.prog (q ++ m :: s)) = g₁ e m q.reverse ∧
    placeOf (p d' e') (.prog (q ++ m :: s)) = g₁ e' m q.reverse
  let Own : ID → Prop := fun i => ∃ site, F (fun _ _ => none) i = some site ∧
    placeOf (p d e) i = some site ∧ placeOf (p d' e') i = some site
  have region : ∀ i, OfEnv d' i ↔ OfEnv d i := fun i => by unfold OfEnv; rw [hd]
  have runEnv : ∀ {i s}, Inst s → Under s i → ¬ OfEnv d i := by
    rintro _ s hs ⟨q, m, rfl⟩ ⟨q', m', hi, _, hm⟩
    have h₁ := (hs m q).2.1
    rw [hi] at h₁
    have h₂ := placeFrom_eq t (row fun _ rest => some rest.length) (0 + d.sites) q' m'
    rw [t.place_outside _ _ (.inl hm)] at h₂
    exact nomatch h₁.symm.trans h₂
  have ownEnv : ∀ {i}, Own i → ¬ OfEnv d i := by
    rintro _ ⟨site, h₀, _⟩ ⟨q', m', rfl, _, hm⟩
    have h₂ := placeFrom_eq t (row fun _ _ => none) (0 + d.sites) q' m'
    rw [t.place_outside _ _ (.inl hm)] at h₂
    exact nomatch h₀.symm.trans h₂
  have hW : World₂ d d' (placeOf (p d e)) (placeOf (p d' e')) Inst Own := by
    refine ⟨?_, runEnv, fun hs hi hn => runEnv hs hi ((region _).mp hn), ownEnv,
      fun ho hn => ownEnv ho ((region _).mp hn), ?_, fun i ⟨_, _, h₁, h₂⟩ => h₁.trans h₂.symm⟩
    · rintro _ s s' hs hs' ⟨q, m, rfl⟩ ⟨q', m', hi⟩
      have hl := (hs m q).2.1.symm.trans ((congrArg _ hi).trans (hs' m' q').2.1)
      have hl := Option.some.inj hl
      rw [List.length_reverse, List.length_reverse] at hl
      exact (List.cons.inj (List.append_inj (ID.prog.inj hi) hl).2).2
    · rintro _ s ⟨site, h₀, _⟩ hs ⟨q, m, rfl⟩
      exact nomatch (hs m q).1.symm.trans h₀
  have envPlace : ∀ (d : Tm [] c) (e : Tm [.shared c] a) (i : ID), OfEnv d i →
      placeOf (pack d e) i = placeOf (p d e) i := by
    rintro d e _ ⟨q, k, rfl, h₀, hk⟩
    exact ((placeOf_placed (pack d e)).bound k h₀ hk q).trans ((placeOf_placed (p d e)).bound k h₀ hk q).symm
  have places : ∀ (d : Tm [] c) (e : Tm [.shared c] a) {s : Supply}, (∀ (m : Nat) (q : List Nat),
      placeOf (p d e) (.prog (q ++ m :: s)) = g₁ e m q.reverse) → ∀ {i j}, Moves d s i j →
      placeOf (pack d e) i = placeOf (p d e) j := by
    intro d e s hs i j hij
    rcases hij with ⟨rfl, hi⟩ | ⟨q, k, rfl, rfl⟩
    · exact envPlace d e _ hi
    · exact (placeOf_eq _ q _).trans ((pack_place d e k _).trans (hs _ q).symm)
  have hN : TwoMap [] := fun _ h => (List.not_mem_nil h).elim
  have hI : Kept₂ d d' e e' (placeOf (p d e)) (placeOf (p d' e')) Inst Own [] [] :=
    ⟨hN, hN, rfl, fun _ _ => rfl, env_start (envPlace d e) (envPlace d' e') h, fun s hs =>
      alike_start₂ (fun _ hi => hW.env hs hi) (fun _ hi => hW.env' hs hi) (places d e fun m q => (hs m q).2.2.1)
        (places d' e' fun m q => (hs m q).2.2.2) h⟩
  refine (outcome_iff (run_log (p d e) 0 ks) (run_log (p d' e') 0 ks)).mpr ?_
  let P : Bool × Bool → ID → Option Nat := fun
    | (false, false) => F fun _ _ => none | (false, true) => F fun _ rest => some rest.length
    | (true, false) => placeOf (p d e) | (true, true) => placeOf (p d' e')
  let g : Bool × Bool → Nat → List Nat → Option Nat := fun
    | (false, false) => fun _ _ => none | (false, true) => fun _ rest => some rest.length
    | (true, false) => g₁ e | (true, true) => g₁ e'
  have hφ : PlacedRow P (fun c => row (g c)) (.cons (b := .code a) Inst (.cons (b := .shared c) () .nil)) :=
    .code (fun s hs m q => ⟨hs (false, false) m q, hs (false, true) m q, hs (true, false) m q, hs (true, true) m q⟩)
      (.shared .nil)
  have hPl : ∀ c, Placed (P c) t (row (g c)) [] (0 + d.sites) := by
    rintro ⟨_ | _, _ | _⟩
    · exact fun m _ _ q => placeFrom_eq ..
    · exact fun m _ _ q => placeFrom_eq ..
    · exact (placeOf_placed (p d e)).body
    · have hb := (placeOf_placed (p d' e')).body
      rw [← hd] at hb
      exact hb
  have e₂ : target (p d' e') 0 = tr kics 0 t (.cons (b := .code a) (runOf d' e')
      (.cons (b := .shared c) (envOf d') .nil)) [] (0 + d.sites) := by rw [hd]; rfl
  rw [e₂]
  exact ((tr_sim 0 t (fits_of_placed (fun i site hi => Kept₂.free hW
      ⟨site, hi (false, false), hi (true, false), hi (true, true)⟩) t hPl hφ)
    (.code (fun _ hs => Kept₂.sim_run hW hs) (.shared (Kept₂.sim_env hW) .nil))).whole hI ks).imp
      fun _ _ _ _ ⟨hv, h⟩ => ⟨hv, h.log⟩

/-- **The first run can be shared**: for every client that shares the result, one that runs the piece once and keeps
what it gives. The second depends on the first alone, not on the environment or the piece. -/
theorem run_once {b : Ty} (t : Tm [.shared a, .shared c] b) : ∃ t' : Tm [.code a, .shared c] b,
    ∀ (d : Tm [] c) (e : Tm [.shared c] a), Agree (.letS d (.letS e t)) (.letS d (.letN e t')) :=
  ⟨_, fun d e => (opened_agree d e t).symm.trans ((packed_agree d e (opened t)).trans (shared_once d e (opened t)))⟩

/-- **Two pieces, each in an environment of its own.** The clients that share the result and those that run the piece
at each use tell the same couples of an environment and a piece apart. Both kinds of clients may ask for the
environment. -/
theorem envs_iff :
    (∀ {b : Ty} (t : Tm [.shared a, .shared c] b), Agree (.letS d (.letS e t)) (.letS d' (.letS e' t))) ↔
    ∀ {b : Ty} (t : Tm [.code a, .shared c] b), Agree (.letS d (.letN e t)) (.letS d' (.letN e' t)) := by
  constructor
  · intro h b t
    refine (pad_agree d d' _).trans (Agree.trans ?_ (pad_agree d' d _).symm)
    refine code_envs₂ (Nat.add_comm ..) (fun t => ?_) t
    exact (packed_agree _ e t).trans (((pad_agree d d' _).symm.trans ((h (packed t)).trans (pad_agree d' d _))).trans
      (packed_agree _ e' t).symm)
  · intro h _ t
    obtain ⟨t', ht⟩ := run_once t
    exact (ht d e).trans ((h t').trans (ht d' e').symm)

/-- **Finitely many tests decide, for any types**: the orders in which the fields of `x` and those of the result can
be asked for, together or in part. -/
theorem envs_tests : (∀ t ∈ tests (.pair c a), Agree (.letS (pack d e) t.2) (.letS (pack d' e') t.2)) ↔
    ∀ {b : Ty} (t : Tm [.code a, .shared c] b), Agree (.letS d (.letN e t)) (.letS d' (.letN e' t)) :=
  fixed_iff.trans envs_iff

end Uses

/-- **For one bit beside one bit, four tests decide**: `x` alone, `y`, `(x, y)` and `(y, x)`. Step REP18 has the last
three for a common environment, where the first can't fail. -/
theorem envs_bits_iff {d d' : Tm [] .bit} {e e' : Tm [.shared .bit] .bit} :
    (Agree d d' ∧ Agree (.letS d (.letS e askY)) (.letS d' (.letS e' askY)) ∧
      Agree (.letS d (.letS e askXY)) (.letS d' (.letS e' askXY)) ∧
      Agree (.letS d (.letS e askYX)) (.letS d' (.letS e' askYX))) ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared .bit] b), Agree (.letS d (.letS e t)) (.letS d' (.letS e' t)) := by
  refine ⟨fun ⟨h₀, h, h', h''⟩ => fixed_iff.mp (tested_tests.mp (tested_bits.mpr ⟨?_, ?_, ?_, ?_⟩)), fun h =>
    ⟨(pack_fst d e).symm.trans (((packed_agree d e _).trans ((h (packed (.fst thePair))).trans
      (packed_agree d' e' _).symm)).trans (pack_fst d' e')), h _, h _, h _⟩⟩
  · exact (pack_fst d e).trans (h₀.trans (pack_fst d' e').symm)
  · exact (pack_snd d e).trans (h.trans (pack_snd d' e').symm)
  · exact (pack_forward d e).trans (h'.trans (pack_forward d' e').symm)
  · exact (pack_backward d e).trans (h''.trans (pack_backward d' e').symm)

end Cleap.Trace.Obs.Uses
