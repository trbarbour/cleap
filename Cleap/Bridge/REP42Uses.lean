import Cleap.Bridge.REP42State
import Cleap.Bridge.REP21Code

/-!
# Cleap.Bridge.REP42Uses: a result demanded again, and a piece run again (step REP42)

doc/TASK-LEAN-AFTER-692.md; doc/DESIGN.md D24, D33, Q22. A closed program `d` gives a shared environment `x` of **any
type** its value. A piece `e` may read `x`. There are two ways to use the piece more than once:

* `let x := d; let y := e; t` shares the result: a second demand of `y` finds it;
* `let x := d; let code y := e; t` runs the piece at each use, always with the one `x`.

Step REP21 proved, for an `x` that is a single bit, that both kinds of clients tell the same pieces apart. **Here this
is proved for every type of `x`, and of the result** (`uses_iff`), as step REP21 conjectured.

A second run finds the environment as the first run left it, and two pieces may leave it in different states. The proof
says why this can't matter. Whatever a run does to the environment, a client that asks for some of its fields could
have done (`run_reach`). So the tests with these fields before the result speak of the next run of the first piece.
And the two states are alike for any later demand of the environment, so the second piece goes the same way from
either (`both_env`).
-/

namespace Cleap.Trace.Obs.Uses

open KicsLean
open PairEnv (beside_refl)

section Runs

variable {a c : Ty} (d : Tm [] c)

/-- The choices of the environment. -/
abbrev OfEnv : ID → Prop := Reg [] 0 (0 + d.sites)
/-- The environment. -/
abbrev envOf : L c := copy d 0 []
/-- The run of the piece at the supply `s`, in the one environment. -/
abbrev runOf (e : Tm [.shared c] a) (s : Supply) : L a := tr kics 0 e (.cons (b := .shared c) (envOf d) .nil) s 0
/-- Both, as a pair. -/
abbrev both (e : Tm [.shared c] a) (s : Supply) : L (.pair c a) := Pair.L.mk (envOf d) (runOf d e s)

/-- The choices of the environment and of the run at `s`. -/
def Near (s : Supply) (i : ID) : Prop := OfEnv d i ∨ Under s i

variable {d} {e : Tm [.shared c] a} {s : Supply} {D E D' : DecisionMap} {P P' : ID → Option Nat}

theorem both_local (hT : TwoMap D) (h : LookOn (Near d s) D E) :
    SimVal (fun i j => i = j ∧ Near d s i) (Beside (Near d s) D E) (.pair c a) (both d e s) (both d e s) :=
  have env := tr_sim 0 d (fits_reg d fun _ hi => beside_free hT h (.inl hi)) .nil
  .pair env (tr_sim 0 e (fits_run e fun _ hi => beside_free hT h (.inr hi)) (.shared env .nil))

theorem new_beside {R : ID → Prop} (hP : ∀ i, R i → P i = P' i) {D' E' : DecisionMap} (h : Beside R D E D' E') :
    New P P' D E D' E' := by
  obtain ⟨l, rfl, rfl, _, hR⟩ := h
  refine ⟨l, l, rfl, rfl, List.map_congr_left fun x hx => ?_⟩
  show (P x.1, _) = (P' x.1, _)
  rw [hP _ (hR x hx)]

/-- Maps that say the same of all these choices are alike for the environment and the run. -/
theorem both_same (hP : ∀ i, Near d s i → P i = P' i) (hT : TwoMap D) (h : LookOn (Near d s) D E) :
    Alike P P' (both d e s) (both d e s) D E :=
  alike_of_sim (both_local hT h) (fun ⟨hij, hi⟩ => hij ▸ hP _ hi) (beside_refl ..) (new_beside hP)

theorem env_same (hP : ∀ i, OfEnv d i → P i = P' i) (hT : TwoMap D) (h : LookOn (OfEnv d) D E) :
    Alike P P' (envOf d) (envOf d) D E :=
  alike_of_sim (copy_local d 0 [] hT h) (fun ⟨hij, hi⟩ => hij ▸ hP _ hi) (beside_refl ..) (new_beside hP)

/-- What a demand decides lies in the region of what is asked. -/
theorem adds_of_sim {b : Ty} {x : L b} {R : ID → Prop} {N : ID → ID → Prop} (h : SimVal N (Beside R D D) b x x)
    {l : Leaf b} {ks r : List Bool} {v : Bool} (hr : demand l x D ks = .ok v D' r) :
    ∃ n, D' = n ++ D ∧ TwoMap n ∧ ∀ x ∈ n, R x.1 := by
  have h := h l D D (beside_refl ..) ks
  rw [hr] at h
  obtain ⟨_, _, n, hn, _, hT, hR⟩ := h
  exact ⟨n, hn, hT, hR⟩

/-- **What a run does to the environment, demands of the environment do.** -/
theorem run_reach (hs : ∀ i, Under s i → ¬ OfEnv d i) (hT : TwoMap D) {l : Leaf a} {ks r : List Bool} {v : Bool}
    (h : demand l (runOf d e s) D ks = .ok v D' r) : ∃ (g : List (Leaf c)) (u vs : List Bool) (D₁ : DecisionMap),
      demands g (envOf d) D u = .ok vs D₁ [] ∧ LookOn (OfEnv d) D' D₁ := by
  let I : DecisionMap → DecisionMap → Prop := fun F G => F = G ∧ TwoMap F ∧
    ∃ (g : List (Leaf c)) (u vs : List Bool) (D₁ : DecisionMap), demands g (envOf d) D u = .ok vs D₁ [] ∧
      LookOn (OfEnv d) F D₁
  have env : SimVal (· = ·) I c (envOf d) (envOf d) := by
    rintro l F _ ⟨rfl, hF, g, u, vs, D₁, h₁, h₂⟩ ks
    have hl := copy_local d 0 [] hF h₂ l F D₁ (beside_refl ..) ks
    change Like _ _ (demand l (envOf d) F ks) (demand l (envOf d) D₁ ks) at hl
    show Like _ _ (demand l (envOf d) F ks) (demand l (envOf d) F ks)
    cases hr : demand l (envOf d) F ks with
    | need i => rfl
    | bad => rw [hr] at hl; exact hl.elim
    | ok v F' r =>
      cases hr' : demand l (envOf d) D₁ ks with
      | need i => rw [hr, hr'] at hl; exact hl.elim
      | bad => rw [hr, hr'] at hl; exact hl.elim
      | ok v' G r' =>
        rw [hr, hr'] at hl
        obtain ⟨rfl, rfl, n, rfl, rfl, hn, _⟩ := hl
        refine ⟨rfl, rfl, rfl, two_append hn hF, g ++ [l], ?_⟩
        obtain ⟨⟨w, _, m₁⟩, _, _⟩ := demand_ends l _ hr'
        obtain ⟨⟨u', hu, m₂⟩, _, _⟩ := demands_ends g _ h₁
        rw [List.append_nil] at hu
        subst hu
        refine ⟨u ++ w, vs ++ [v], n ++ D₁, ?_, h₂.append n⟩
        have m₁ := m₁ []
        rw [List.append_nil] at m₁
        rw [demands_snoc, m₂]
        show (demand l (envOf d) D₁ w).bind _ = _
        rw [m₁]
        rfl
  have own : ∀ i, Under s i → Free (· = ·) I i := fun i hi => by
    refine ⟨rfl, fun h => by rw [h.1], fun h hd => two_look h.2.1 hd, ?_⟩
    rintro F _ ⟨rfl, hF, g, u, vs, D₁, h₁, h₂⟩ _ k
    refine ⟨rfl, hF.cons i k, g, u, vs, D₁, h₁, fun j hj => ?_⟩
    exact (Grows.lookup_cons_ne (fun hij => hs i hi (by cases hij; exact hj)) _ _).trans (h₂ j hj)
  have hr := tr_sim 0 e (fits_run e own) (.shared env .nil) l D D ⟨rfl, hT, [], [], [], D, rfl, fun _ _ => rfl⟩ ks
  change Like _ _ (demand l (runOf d e s) D ks) (demand l (runOf d e s) D ks) at hr
  rw [h] at hr
  exact hr.2.2.2.2

/-- A decision outside of the environment changes nothing there. -/
theorem env_cons {i : ID} (hi : ¬ OfEnv d i) (hT : TwoMap D) (k : Bool) :
    Alike P P (envOf d) (envOf d) D ((i, dec k) :: D) :=
  env_same (fun _ _ => rfl) hT fun _ hj =>
    (Grows.lookup_cons_ne (fun hij => hi (by cases hij; exact hj)) _ _).symm

/-- **One run, in two states of the environment that are alike.** -/
theorem both_env (hs : ∀ i, Under s i → ¬ OfEnv d i) (hD : TwoMap D) (hE : TwoMap E)
    (h : Alike P P (envOf d) (envOf d) D E) (hl : LookOn (Under s) D E) :
    Alike P P (both d e s) (both d e s) D E := by
  let I : DecisionMap → DecisionMap → Prop := fun F G => TwoMap F ∧ TwoMap G ∧
    Alike P P (envOf d) (envOf d) F G ∧ LookOn (Under s) F G ∧ New P P D E F G
  have env : SimVal (fun i j => P i = P j) I c (envOf d) (envOf d) := by
    rintro l F G ⟨hF, hG, hA, hL, hN⟩ ks
    have h₁ := hA.one l ks
    cases hr : demand l (envOf d) F ks <;> cases hr' : demand l (envOf d) G ks <;> rw [hr, hr'] at h₁ <;>
      first | exact h₁.elim | skip
    · obtain ⟨hk, hv, hN', hA'⟩ := h₁
      obtain ⟨n, rfl, hn, hR⟩ := adds_of_sim (copy_local d 0 [] hF fun _ _ => rfl) hr
      obtain ⟨m, rfl, hm, hR'⟩ := adds_of_sim (copy_local d 0 [] hG fun _ _ => rfl) hr'
      refine ⟨hk, hv, two_append hn hF, two_append hm hG, hA', fun i hi => ?_, hN.trans hN'⟩
      exact (LookOn.outside (R := Under s) (fun x hx hu => hs _ hu (hR x hx)) i hi).trans ((hL i hi).trans
        (LookOn.outside (R := Under s) (fun x hx hu => hs _ hu (hR' x hx)) i hi).symm)
    · exact h₁
  have own : ∀ i, Under s i → Free (fun i j => P i = P j) I i := fun i hi => by
    refine ⟨rfl, fun h => h.2.2.2.1 i hi, fun h hd => two_look h.1 hd, ?_⟩
    rintro F G ⟨hF, hG, hA, hL, n, n', rfl, rfl, hn⟩ _ k
    refine ⟨hF.cons i k, hG.cons i k, ?_, hL.cons _, (i, dec k) :: n, (i, dec k) :: n', rfl, rfl, ?_⟩
    · exact ((env_cons (hs i hi) hF k).symm.trans hA).trans (env_cons (hs i hi) hG k)
    · exact congrArg ((P i, _) :: ·) hn
  exact alike_of_sim (I := I) (.pair env (tr_sim 0 e (fits_run e own) (.shared env .nil))) (fun h => h)
    ⟨hD, hE, h, hl, [], [], rfl, rfl, rfl⟩ fun h => h.2.2.2.2

end Runs

/-! ## Two programs, run by run -/

section Kept

variable {a c : Ty} (d : Tm [] c) (e e' : Tm [.shared c] a) (P P' : ID → Option Nat) (Inst : Supply → Prop)
  (Own : ID → Prop)

/-- What the proof needs of the numbering: the environment, the runs and the client have their choices apart, and the
places agree outside of the runs. -/
structure World : Prop where
  inst : ∀ {i s s'}, Inst s → Inst s' → Under s i → Under s' i → s = s'
  env : ∀ {i s}, Inst s → Under s i → ¬ OfEnv d i
  ownEnv : ∀ {i}, Own i → ¬ OfEnv d i
  own : ∀ {i s}, Own i → Inst s → ¬ Under s i
  place : ∀ i, OfEnv d i → P i = P' i
  ownPlace : ∀ i, Own i → P i = P' i

/-- **What two programs keep in common**, whatever has been asked of them: the same events, the same decisions of the
client, and for each run, done or still to come, the environment and the run are alike. -/
structure Kept (D E : DecisionMap) : Prop where
  two : TwoMap D
  two' : TwoMap E
  log : D.map (decisionView P) = E.map (decisionView P')
  look : LookOn Own D E
  env : Alike P P' (envOf d) (envOf d) D E
  runs : ∀ s, Inst s → Alike P P' (both d e s) (both d e' s) D E

variable {d e e' P P' Inst Own}

theorem not_near (hW : World d P P' Inst Own) {i : ID} (hi : Own i) {s : Supply} (hs : Inst s) : ¬ Near d s i :=
  fun h => h.elim (hW.ownEnv hi) (hW.own hi hs)

theorem Kept.free (hW : World d P P' Inst Own) {i : ID} (hi : Own i) :
    Free (fun i j => P i = P' j) (Kept d e e' P P' Inst Own) i := by
  refine ⟨hW.ownPlace i hi, fun h => h.look i hi, fun h hd => two_look h.two hd, fun {D E} h _ k =>
    ⟨h.two.cons i k, h.two'.cons i k, ?_, h.look.cons _, ?_, fun s hs => ?_⟩⟩
  · show (P i, _) :: D.map _ = (P' i, _) :: E.map _
    rw [hW.ownPlace i hi, h.log]
  · exact ((env_cons (hW.ownEnv hi) h.two k).symm.trans h.env).trans (env_cons (hW.ownEnv hi) h.two' k)
  · have out : ∀ D : DecisionMap, LookOn (Near d s) D ((i, dec k) :: D) := fun D j hj =>
      (Grows.lookup_cons_ne (fun hij => not_near hW hi hs (by cases hij; exact hj)) _ _).symm
    exact ((both_same (fun _ _ => rfl) h.two (out D)).symm.trans (h.runs s hs)).trans
      (both_same (fun _ _ => rfl) h.two' (out E))

/-- The client asks for a field of the environment. -/
theorem Kept.sim_env (hW : World d P P' Inst Own) :
    SimVal (fun i j => P i = P' j) (Kept d e e' P P' Inst Own) c (envOf d) (envOf d) := fun l D E h ks => by
  have h₁ := h.env.one l ks
  have h₂ := fun s hs => (h.runs s hs).one (.fst l) ks
  change ∀ s, Inst s → Like _ _ (demand l (envOf d) D ks) (demand l (envOf d) E ks) at h₂
  cases hr : demand l (envOf d) D ks <;> cases hr' : demand l (envOf d) E ks <;> rw [hr, hr'] at h₁ <;>
    first | exact h₁.elim | exact h₁ | skip
  rw [hr, hr'] at h₂
  obtain ⟨hk, hv, hN, hA⟩ := h₁
  obtain ⟨n, rfl, hn, hR⟩ := adds_of_sim (copy_local d 0 [] h.two fun _ _ => rfl) hr
  obtain ⟨m, rfl, hm, hR'⟩ := adds_of_sim (copy_local d 0 [] h.two' fun _ _ => rfl) hr'
  refine ⟨hk, hv, two_append hn h.two, two_append hm h.two', hN.log h.log, fun i hi => ?_, hA,
    fun s hs => (h₂ s hs).2.2.2⟩
  exact (LookOn.outside (R := Own) (fun x hx hu => hW.ownEnv hu (hR x hx)) i hi).trans ((h.look i hi).trans
    (LookOn.outside (R := Own) (fun x hx hu => hW.ownEnv hu (hR' x hx)) i hi).symm)

/-- **The client runs the piece**, for the first time or again. -/
theorem Kept.sim_run (hW : World d P P' Inst Own) {s : Supply} (hs : Inst s) :
    SimVal (fun i j => P i = P' j) (Kept d e e' P P' Inst Own) a (runOf d e s) (runOf d e' s) := fun l D E h ks => by
  have h₁ := (h.runs s hs).one (.snd l) ks
  change Like _ _ (demand l (runOf d e s) D ks) (demand l (runOf d e' s) E ks) at h₁
  cases hr : demand l (runOf d e s) D ks <;> cases hr' : demand l (runOf d e' s) E ks <;> rw [hr, hr'] at h₁ <;>
    first | exact h₁.elim | exact h₁ | skip
  obtain ⟨hk, hv, hN, hA⟩ := h₁
  obtain ⟨n, rfl, hn, hR⟩ := adds_of_sim (x := both d e s) (l := .snd l) (both_local h.two fun _ _ => rfl) hr
  obtain ⟨m, rfl, hm, hR'⟩ := adds_of_sim (x := both d e' s) (l := .snd l) (both_local h.two' fun _ _ => rfl) hr'
  refine ⟨hk, hv, two_append hn h.two, two_append hm h.two', hN.log h.log, fun i hi => ?_, hA.fst, fun s' hs' => ?_⟩
  · exact (LookOn.outside (R := Own) (fun x hx hu => not_near hW hu hs (hR x hx)) i hi).trans ((h.look i hi).trans
      (LookOn.outside (R := Own) (fun x hx hu => not_near hW hu hs (hR' x hx)) i hi).symm)
  by_cases hss : s' = s
  · subst hss
    exact hA
  -- The fields that the first piece has asked for, asked for by a client.
  obtain ⟨g, u, vs, D₁, hg, hD₁⟩ := run_reach (fun _ hi => hW.env hs hi) h.two hr
  have h₂ := (h.runs s' hs').next (g.map .fst) u
  rw [demands_fst, demands_fst, hg] at h₂
  cases hg' : demands g (envOf d) E u with
  | need i => rw [hg'] at h₂; exact h₂.elim
  | bad => rw [hg'] at h₂; exact h₂.elim
  | ok vs' E₁ r' =>
    rw [hg'] at h₂
    obtain ⟨rfl, rfl, _, hA₁⟩ := h₂
    have far : ∀ i, Under s' i → ¬ Near d s i := fun i hi hn =>
      hn.elim (hW.env hs' hi) fun hn => hss (hW.inst hs' hs hi hn)
    -- Demands of the environment decide nothing in the run at `s'`.
    have only : ∀ {D D₁ : DecisionMap} {vs : List Bool}, TwoMap D → demands g (envOf d) D u = .ok vs D₁ [] →
        TwoMap D₁ ∧ LookOn (Under s') D₁ D := fun {D D₁ vs} hT hg => by
      have hl := (copy_local d 0 [] hT (fun _ _ => rfl)).demands g (beside_refl _ D D) u
      change Like _ _ (demands g (envOf d) D u) (demands g (envOf d) D u) at hl
      rw [hg] at hl
      obtain ⟨_, _, p, rfl, _, hp, hR⟩ := hl
      exact ⟨two_append hp hT, LookOn.outside fun x hx hu => hW.env hs' hu (hR x hx)⟩
    obtain ⟨_, look₁⟩ := only h.two hg
    obtain ⟨two₁, look₂⟩ := only h.two' hg'
    have start : Alike P P (both d e s') (both d e s') (n ++ D) D₁ :=
      both_same (fun _ _ => rfl) (two_append hn h.two) fun i hi => hi.elim (hD₁ i) fun hi =>
        (LookOn.outside (R := Under s') (fun x hx hu => far _ hu (hR x hx)) i hi).trans (look₁ i hi).symm
    have mid := start.trans hA₁
    refine mid.trans (both_env (fun _ hi => hW.env hs' hi) two₁ (two_append hm h.two') (mid.fst.symm.trans hA.fst)
      fun i hi => (look₂ i hi).trans
        (LookOn.outside (R := Under s') (fun x hx hu => far _ hu (hR' x hx)) i hi).symm)

end Kept

/-! ## The tests, for a run numbered elsewhere -/

section Moved

variable {a c : Ty} (d : Tm [] c)

/-- The choice `i` of the closed pair of `x` and the result is the choice `j` of the environment and the run at `s`. -/
def Moves (s : Supply) (i j : ID) : Prop := (i = j ∧ OfEnv d i) ∨
  ∃ (q : List Nat) (k : Nat), i = .prog (q ++ (0 + d.sites + k) :: []) ∧ j = .prog (q ++ (0 + k) :: s)

/-- Maps with the same decisions about choices that correspond. -/
def Renamed (s : Supply) (D E : DecisionMap) : Prop := ∃ l : List ((ID × ID) × Bool),
  (∀ x ∈ l, Moves d s x.1.1 x.1.2) ∧ D = l.map (fun x => (x.1.1, dec x.2)) ∧ E = l.map (fun x => (x.1.2, dec x.2))

variable {d} {s : Supply}

theorem Moves.inj (hs : ∀ i, Under s i → ¬ OfEnv d i) {i j i' j' : ID} (h : Moves d s i j) (h' : Moves d s i' j') :
    i = i' ↔ j = j' := by
  have out : ∀ (q : List Nat) (k : Nat), ¬ OfEnv d (.prog (q ++ (0 + d.sites + k) :: [])) := by
    rintro q k ⟨q', k', hi, _, hk⟩
    rw [← (prog_inj hi).2] at hk
    exact Nat.not_lt.mpr (Nat.le_add_right ..) hk
  rcases h with ⟨rfl, hi⟩ | ⟨q, k, rfl, rfl⟩ <;> rcases h' with ⟨rfl, hi'⟩ | ⟨q', k', rfl, rfl⟩
  · exact Iff.rfl
  · exact ⟨fun h => (out q' k' (h ▸ hi)).elim, fun h => (hs _ ⟨q', _, h⟩ hi).elim⟩
  · exact ⟨fun h => (out q k (h ▸ hi')).elim, fun h => (hs _ ⟨q, _, h.symm⟩ hi').elim⟩
  · constructor
    · intro h
      obtain ⟨rfl, h₂⟩ := prog_inj h
      rw [Nat.add_left_cancel h₂]
    · intro h
      obtain ⟨rfl, h₂⟩ := prog_inj h
      rw [Nat.add_left_cancel h₂]

theorem Renamed.look (hs : ∀ i, Under s i → ¬ OfEnv d i) {i j : ID} (h : Moves d s i j) :
    ∀ l : List ((ID × ID) × Bool), (∀ x ∈ l, Moves d s x.1.1 x.1.2) →
    (l.map fun x => (x.1.1, dec x.2) : DecisionMap).lookup i = (l.map fun x => (x.1.2, dec x.2) : DecisionMap).lookup j
  | [], _ => rfl
  | ((i', j'), k) :: l, hl => by
    have hi := h.inj hs (hl _ List.mem_cons_self)
    have ih := Renamed.look hs h l fun x hx => hl x (List.mem_cons_of_mem _ hx)
    by_cases e : i = i'
    · cases e
      cases hi.mp rfl
      exact (Grows.lookup_cons_self ..).trans (Grows.lookup_cons_self ..).symm
    · exact (Grows.lookup_cons_ne e _ _).trans (ih.trans (Grows.lookup_cons_ne (fun e' => e (hi.mpr e')) _ _).symm)

theorem twin_moves (hs : ∀ i, Under s i → ¬ OfEnv d i) {i j : ID} (h : Moves d s i j) :
    Twin (Moves d s) (Renamed d s) i j := by
  refine ⟨h, ?_, ?_, ?_⟩
  · rintro _ _ ⟨l, hl, rfl, rfl⟩
    exact Renamed.look hs h l hl
  · rintro _ _ _ ⟨l, hl, rfl, rfl⟩ hd
    refine two_look (fun x hx => ?_) hd
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨y.2, rfl⟩
  · rintro _ _ ⟨l, hl, rfl, rfl⟩ _ k
    refine ⟨((i, j), k) :: l, fun x hx => ?_, rfl, rfl⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h
    · exact hl x hx

/-- **The closed pair, and the environment with a run at `s`, are read alike.** -/
theorem pack_moved (hs : ∀ i, Under s i → ¬ OfEnv d i) (e : Tm [.shared c] a) :
    SimVal (Moves d s) (Renamed d s) (.pair c a) (copy (pack d e) 0 []) (both d e s) := by
  have env : SimVal (Moves d s) (Renamed d s) c (envOf d) (envOf d) :=
    tr_two (twin_moves hs) 0 d (fun q k hk =>
      .inl ⟨rfl, q, 0 + k, rfl, Nat.le_add_right .., Nat.add_lt_add_left hk 0⟩) .nil
  exact .pair env (tr_two (twin_moves hs) 0 e (fun q k _ => .inr ⟨q, k, rfl, rfl⟩) (.shared env .nil))

/-- **What the clients of the shared pair say of a run at `s`.** -/
theorem alike_start {e e' : Tm [.shared c] a} {P P' : ID → Option Nat} (hs : ∀ i, Under s i → ¬ OfEnv d i)
    (hP : ∀ {i j}, Moves d s i j → placeOf (pack d e) i = P j)
    (hP' : ∀ {i j}, Moves d s i j → placeOf (pack d e') i = P' j)
    (h : ∀ {b : Ty} (t : Tm [.shared (.pair c a)] b), Agree (.letS (pack d e) t) (.letS (pack d e') t)) :
    Alike P P' (both d e s) (both d e' s) [] [] := fun g ks => by
  cases g with
  | nil => exact ⟨rfl, rfl, [], [], rfl, rfl, rfl⟩
  | cons l ls =>
    have T := demands_of_test (h (tup l ls)) 0 (placeOf_placed _) (placeOf_placed _) ks
    have start : Renamed d s [] [] := ⟨[], fun _ h => (List.not_mem_nil h).elim, rfl, rfl⟩
    have h₁ := (pack_moved hs e).demands (l :: ls) start ks
    have h₂ := (pack_moved hs e').demands (l :: ls) start ks
    have view : ∀ {Q R : ID → Option Nat}, (∀ {i j}, Moves d s i j → Q i = R j) → ∀ {D E : DecisionMap},
        Renamed d s D E → D.map (decisionView Q) = E.map (decisionView R) := by
      rintro Q R hQ _ _ ⟨l, hl, rfl, rfl⟩
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      show (Q x.1.1, _) = (R x.1.2, _)
      rw [hQ (hl x hx)]
    change LikeLog _ _ (demands (l :: ls) (copy (pack d e) 0 []) [] ks) (demands (l :: ls) (copy (pack d e') 0 []) [] ks) at T
    revert h₁ h₂ T
    cases demands (l :: ls) (copy (pack d e) 0 []) [] ks <;> cases demands (l :: ls) (copy (pack d e') 0 []) [] ks <;>
      cases demands (l :: ls) (both d e s) [] ks <;> cases demands (l :: ls) (both d e' s) [] ks <;> intro h₁ h₂ T <;>
      first | exact T.elim | exact h₁.elim | exact h₂.elim | skip
    · obtain ⟨rfl, rfl, hT⟩ := T
      obtain ⟨rfl, rfl, r₁⟩ := h₁
      obtain ⟨rfl, rfl, r₂⟩ := h₂
      exact ⟨rfl, rfl, _, _, (List.append_nil _).symm, (List.append_nil _).symm,
        (view hP r₁).symm.trans (hT.trans (view hP' r₂))⟩
    · exact (hP h₁).symm.trans (Eq.trans T (hP' h₂))

/-- The places of the piece in the pair, after those of the environment. -/
theorem pack_place (d : Tm [] c) (e : Tm [.shared c] a) (k : Nat) (rest : List Nat) :
    (pack d e).place .nil 0 (0 + d.sites + k) rest = e.place (.cons (b := .shared c) () .nil) 0 (0 + k) rest := by
  refine (place_body _ _ _ rest (Nat.not_lt.mpr (Nat.le_add_right ..))).trans ?_
  have shift : e.place (.cons (b := .shared c) () .nil) (0 + d.sites) (0 + d.sites + k) rest =
      e.place (.cons (b := .shared c) () .nil) 0 (0 + k) rest := by
    have h := place_add e (.cons (b := .shared c) () .nil) 0 (0 + k) rest d.sites
    rw [Nat.add_right_comm] at h
    exact h
  by_cases hk : 0 + d.sites + k < 0 + d.sites + e.sites
  · exact (place_bound _ _ _ rest hk).trans shift
  · refine (place_body _ _ _ rest hk).trans (Eq.trans ?_ shift)
    refine Eq.trans ?_ (e.place_outside _ _ (.inr (Nat.not_lt.mp hk))).symm
    exact ite_self none

end Moved

/-! ## The theorem -/

section Uses

variable {a c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] a}

/-- **Every client that runs the piece at each use, in a shared environment of any type**: if no client of the shared
pair of `x` and the result tells the pieces apart, no such client does. -/
theorem code_any (h : ∀ {b : Ty} (t : Tm [.shared (.pair c a)] b), Agree (.letS (pack d e) t) (.letS (pack d e') t))
    {b : Ty} (t : Tm [.code a, .shared c] b) : Agree (.letS d (.letN e t)) (.letS d (.letN e' t)) := by
  intro ks
  let p : Tm [.shared c] a → Tm [] b := fun e => .letS d (.letN e t)
  let row : (Nat → List Nat → Option Nat) → Row PlaceName [.code a, .shared c] := fun g =>
    .cons (b := .code a) g (.cons (b := .shared c) () .nil)
  let F : (Nat → List Nat → Option Nat) → ID → Option Nat := fun g => placeFrom t (row g) (0 + d.sites)
  let g₁ : Tm [.shared c] a → Nat → List Nat → Option Nat := fun e m rest =>
    e.place (.cons (b := .shared c) () .nil) 0 m rest
  -- A run has no place in the first of these, and tells how deep it is in the second.
  let Inst : Supply → Prop := fun s => ∀ (m : Nat) (q : List Nat),
    F (fun _ _ => none) (.prog (q ++ m :: s)) = none ∧
    F (fun _ rest => some rest.length) (.prog (q ++ m :: s)) = some q.reverse.length ∧
    placeOf (p e) (.prog (q ++ m :: s)) = g₁ e m q.reverse ∧
    placeOf (p e') (.prog (q ++ m :: s)) = g₁ e' m q.reverse
  let Own : ID → Prop := fun i => ∃ site, F (fun _ _ => none) i = some site ∧
    placeOf (p e) i = some site ∧ placeOf (p e') i = some site
  have envPlace : ∀ (e : Tm [.shared c] a) (q : List Nat) (k : Nat), 0 ≤ k → k < 0 + d.sites →
      placeOf (p e) (.prog (q ++ k :: [])) = d.place .nil 0 k q.reverse := fun e q k h₀ hk =>
    (placeOf_placed (p e)).bound k h₀ hk q
  have hW : World d (placeOf (p e)) (placeOf (p e')) Inst Own := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ s s' hs hs' ⟨q, m, rfl⟩ ⟨q', m', hi⟩
      have hl := (hs m q).2.1.symm.trans ((congrArg _ hi).trans (hs' m' q').2.1)
      have hl := Option.some.inj hl
      rw [List.length_reverse, List.length_reverse] at hl
      exact (List.cons.inj (List.append_inj (ID.prog.inj hi) hl).2).2
    · rintro _ s hs ⟨q, m, rfl⟩ ⟨q', m', hi, _, hm⟩
      have h₁ := (hs m q).2.1
      rw [hi] at h₁
      have h₂ := placeFrom_eq t (row fun _ rest => some rest.length) (0 + d.sites) q' m'
      rw [t.place_outside _ _ (.inl hm)] at h₂
      exact nomatch h₁.symm.trans h₂
    · rintro _ ⟨site, h₀, _⟩ ⟨q', m', rfl, _, hm⟩
      have h₂ := placeFrom_eq t (row fun _ _ => none) (0 + d.sites) q' m'
      rw [t.place_outside _ _ (.inl hm)] at h₂
      exact nomatch h₀.symm.trans h₂
    · rintro _ s ⟨site, h₀, _⟩ hs ⟨q, m, rfl⟩
      exact nomatch (hs m q).1.symm.trans h₀
    · rintro _ ⟨q, m, rfl, hm, hm'⟩
      exact (envPlace e q m hm hm').trans (envPlace e' q m hm hm').symm
    · exact fun i ⟨_, _, h₁, h₂⟩ => h₁.trans h₂.symm
  have places : ∀ (e : Tm [.shared c] a) {s : Supply}, (∀ (m : Nat) (q : List Nat),
      placeOf (p e) (.prog (q ++ m :: s)) = g₁ e m q.reverse) → ∀ {i j}, Moves d s i j →
      placeOf (pack d e) i = placeOf (p e) j := by
    intro e s hs i j hij
    rcases hij with ⟨rfl, q, k, rfl, h₀, hk⟩ | ⟨q, k, rfl, rfl⟩
    · exact ((placeOf_placed (pack d e)).bound k h₀ hk q).trans (envPlace e q k h₀ hk).symm
    · have hp : placeOf (pack d e) (.prog (q ++ (0 + d.sites + k) :: [])) =
          (pack d e).place .nil 0 (0 + d.sites + k) q.reverse := by
        show (match (q ++ [0 + d.sites + k]).reverse with
          | [] => none
          | k :: rest => (pack d e).place .nil 0 k rest) = _
        rw [List.reverse_append]
        rfl
      exact hp.trans ((pack_place d e k _).trans (hs _ q).symm)
  have hN : TwoMap [] := fun _ h => (List.not_mem_nil h).elim
  have hI : Kept d e e' (placeOf (p e)) (placeOf (p e')) Inst Own [] [] :=
    ⟨hN, hN, rfl, fun _ _ => rfl, env_same hW.place hN fun _ _ => rfl, fun s hs =>
      alike_start (fun _ hi => hW.env hs hi) (places e fun m q => (hs m q).2.2.1) (places e' fun m q => (hs m q).2.2.2) h⟩
  refine (outcome_iff (run_log (p e) 0 ks) (run_log (p e') 0 ks)).mpr ?_
  let P : Bool × Bool → ID → Option Nat := fun
    | (false, false) => F fun _ _ => none | (false, true) => F fun _ rest => some rest.length
    | (true, false) => placeOf (p e) | (true, true) => placeOf (p e')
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
    · exact (placeOf_placed (p e)).body
    · exact (placeOf_placed (p e')).body
  exact ((tr_sim 0 t (fits_of_placed (fun i site hi => Kept.free hW
      ⟨site, hi (false, false), hi (true, false), hi (true, true)⟩) t hPl hφ)
    (.code (fun _ hs => Kept.sim_run hW hs) (.shared (Kept.sim_env hW) .nil))).whole hI ks).imp
      fun _ _ _ _ ⟨hv, h⟩ => ⟨hv, h.log⟩

/-- **To demand a result again, and to run the piece again, in one shared environment of any type.** The clients that
share the result and those that run the piece at each use tell the same pieces apart. -/
theorem uses_iff :
    (∀ {b : Ty} (t : Tm [.shared a, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t))) ↔
    ∀ {b : Ty} (t : Tm [.code a, .shared c] b), Agree (.letS d (.letN e t)) (.letS d (.letN e' t)) := by
  constructor
  · intro h b t
    exact code_any (fun t => (packed_agree d e t).trans ((h (packed t)).trans (packed_agree d e' t).symm)) t
  · -- Such a client can run the piece once, and share the result.
    intro h _ t
    have key : ∀ e, Agree (.letS d (.letS e t)) _ := fun e =>
      (opened_agree d e t).symm.trans ((packed_agree d e (opened t)).trans (shared_once d e (opened t)))
    exact (key e).trans ((h _).trans (key e').symm)

/-! ## For a piece that gives a bit -/

open FieldsEnv (SameOn order orders res client client_iff fields_iff)

/-- **The orders of step REP29 decide the clients that run the piece at each use.** So does every family of orders
that decides the clients sharing the result. -/
theorem fields_code {d : Tm [] c} {e e' : Tm [.shared c] .bit} : (∀ o ∈ orders c, SameOn d e e' (order o.1 o.2)) ↔
    ∀ {b : Ty} (t : Tm [.code .bit, .shared c] b), Agree (.letS d (.letN e t)) (.letS d (.letN e' t)) :=
  fields_iff.trans uses_iff

/-- The shared result, asked for once and twice. -/
abbrev once : Tm [.shared .bit, .shared c] .bit := .var .here
abbrev again : Tm [.shared .bit, .shared c] (.pair .bit .bit) := .pair (.var .here) (.var .here)
/-- Two runs of the piece. -/
abbrev rerun : Tm [.code .bit, .shared c] (.pair .bit .bit) := .pair (.call .here) (.call .here)

/-- A bit, asked for twice: the second demand finds it. -/
theorem demands_twice {a : Ty} (l : Leaf a) (x : L a) (D : DecisionMap) (ks : List Bool) :
    demands [l, l] x D ks = (demand l x D ks).bind fun v D ks => .ok [v, v] D ks := by
  show (demand l x D ks).bind _ = _
  cases hr : demand l x D ks with
  | need i => rfl
  | bad => rfl
  | ok v D₁ r =>
    show ((demand l x D₁ r).bind _).bind _ = _
    rw [(demand_ends l x hr).settled D₁ (Ext.refl _)]
    rfl

/-- **A second demand of a shared result shows nothing**: two pieces agree when it is asked for twice exactly if they
agree when it is asked for once. -/
theorem again_iff_once {d : Tm [] c} {e e' : Tm [.shared c] .bit} :
    Agree (.letS d (.letS e again)) (.letS d (.letS e' again)) ↔
    Agree (.letS d (.letS e once)) (.letS d (.letS e' once)) := by
  have snd : ∀ e : Tm [.shared c] .bit, (show L .bit from sndL 0 (Pair.L.mk (envOf d) (FieldsEnv.piece d e))) = _ :=
    fun e => snd_mk (a := c) (b := .bit) 0 (envOf d) (FieldsEnv.piece d e)
  have h₁ : ∀ e : Tm [.shared c] .bit, Agree (.letS (pack d e) (tup res [])) (.letS d (.letS e once)) := fun e =>
    agree_of_target (snd e) (place_two d e _ _ fun _ _ _ _ => rfl)
  have h₂ : ∀ e : Tm [.shared c] .bit, Agree (.letS (pack d e) (tup res [res])) (.letS d (.letS e again)) := fun e =>
    agree_of_target (mk_congr (snd e) (snd e)) (place_two d e _ _ fun _ _ _ _ => rfl)
  have k₁ : Agree (.letS d (.letS e once)) (.letS d (.letS e' once)) ↔ SameOn d e e' [res] :=
    Iff.trans ⟨fun h => (h₁ e).trans (h.trans (h₁ e').symm), fun h => (h₁ e).symm.trans (h.trans (h₁ e'))⟩
      PairEnv.test_iff_demands
  have k₂ : Agree (.letS d (.letS e again)) (.letS d (.letS e' again)) ↔ SameOn d e e' [res, res] :=
    Iff.trans ⟨fun h => (h₂ e).trans (h.trans (h₂ e').symm), fun h => (h₂ e).symm.trans (h.trans (h₂ e'))⟩
      PairEnv.test_iff_demands
  refine k₂.trans (Iff.trans (forall_congr' fun ks => ?_) k₁.symm)
  rw [demands_twice, demands_twice, demands_one, demands_one]
  cases demand res (FieldsEnv.both d e) [] ks <;> cases demand res (FieldsEnv.both d e') [] ks <;>
    first | exact Iff.rfl | skip
  exact ⟨fun ⟨hk, hv, h⟩ => ⟨hk, congrArg (·.drop 1) hv, h⟩, fun ⟨hk, hv, h⟩ => ⟨hk, by cases hv; rfl, h⟩⟩

end Uses

end Cleap.Trace.Obs.Uses
