import Cleap.Tests.EmptyLog
import KicsLean.IntervalCloser
import KicsLean.ExtremalCloser
import Cleap.Bridge.Statement

/-!
# K7's rounds at every stage (step K3, part K3.2: J3, J4)

doc/TASK-K3.md J3, J4, G6; REPORT-S4 F7. `k7 = one ? (let x free; x + 1 = 0 &> x)`. Step S4 pinned
its rounds for stages `0..5` (with `pairCloser`) and `0..7` (with no closer), and its report read
the tables as universal claims. This module proves them for every stage, by evaluating the round
symbolically in its credit and node budget.

* **The term does not depend on the stage** (`k7_L_succ`): from program fuel 1 on, `k7.L` is one
  term `t7`; the stage changes only the solver's radius, the credit and the node budget.
* **The round** (`pbfs7`): at credit `c ≥ 2` and at least four nodes, the root has two children,
  the plain leaf `plainB` and the constrained branch `b2`; `b2` posts the guard `x + 1 = 0`, which
  gives the child `b3` with store `Γ7` (`x ≥ 0` and `x + 1 = 0`, the brief's `contra`); the check
  of `b3` gets fuel `min 5 (c / 2) ≥ 1`. The search then depends on the solver only through that
  check (`search7_closed`, `search7_unknown`).
* **J3** (`k7_interval_exhaustive`, `k7_interval_covered`): with the interval closer, `Γ7` closes at
  every radius and fuel (`solve_interval_Γ7`, from J1), so every round from stage 2 is exhaustive
  and its only candidate is the plain answer, witnessed by the empty model; that answer holds
  under `σP`. Stages 0 and 1 are not exhaustive (`k7_stages_interval`).
* **J4** (`k7_noCloser_never`): with no closer, the box step answers unknown on `Γ7` at every
  radius (its bounds cross: `lo = 0`, `hi = -1`, `refSolver_Γ7`), so no round at any stage is
  exhaustive, and from stage 2 each round has an unresolved candidate.
-/

namespace Cleap.Tests.K7Rounds

set_option synthInstance.maxSize 1024

open KicsLean
open KicsLean.Linear
open Cleap.Tests.EmptyLog

/-- `k7`'s term from program fuel 1 on. -/
def t7 : Cleap.Std.N.L := k7.L 1 Supply.root

theorem k7_L_succ (n : Nat) : k7.L (n + 1) Supply.root = t7 := rfl

/-- The constrained branch: the site `[2]` takes its second alternative. -/
def b2 : Branch := ⟨[(.prog [2], .ctor 1 0)], []⟩

/-- The guard `x + 1 = 0`. -/
def g7 : LinAtom := { terms := [(.prog [0], 1)], const := 1, rel := .eq }

/-- `b2` with the guard posted. -/
def b3 : Branch := ⟨[(.prog [2], .ctor 1 0)], [(.prog [1], g7)]⟩

/-- The store of `b3`: `x ≥ 0` (the type of `x`) and `x + 1 = 0`. -/
def Γ7 : List Atom := [.le ⟨[-1], 0⟩, .eq ⟨[1], 1⟩]

/-! ## The probes of the four nodes -/

theorem p_root : BranchProbe.bprobe Branch.root t7 = .need (.prog [2]) [0, 0] := rfl

theorem kids_root :
    bchildren k7.ctx Branch.root (.need (.prog [2]) [0, 0] : BProbe Cleap.Std.N.L) =
      [plainB, b2] := rfl

theorem p_b2_isPost : (match BranchProbe.bprobe b2 t7 with
    | .post g a => decide (g = .prog [1] ∧ a = g7) | _ => false) = true := by
  decide +kernel

theorem p_b2 : BranchProbe.bprobe b2 t7 = .post (.prog [1]) g7 := by
  have h := p_b2_isPost; revert h
  cases BranchProbe.bprobe b2 t7 with
  | post g a => simp only [decide_eq_true_eq]; rintro ⟨rfl, rfl⟩; rfl
  | _ => intro h; cases h

theorem kids_b2 : bchildren k7.ctx b2 (.post (.prog [1]) g7 : BProbe Cleap.Std.N.L) = [b3] := rfl

theorem refusal_b2 : refusalOf k7.ctx b2 (.post (.prog [1]) g7 : BProbe Cleap.Std.N.L) = none :=
  rfl

theorem p_plain_isValue : (match BranchProbe.bprobe plainB t7 with
    | .value _ => true | _ => false) = true := by
  decide +kernel

theorem p_plain : ∃ a, BranchProbe.bprobe plainB t7 = .value a := by
  have h := p_plain_isValue; revert h; cases BranchProbe.bprobe plainB t7 <;> simp

theorem p_b3_isValue : (match BranchProbe.bprobe b3 t7 with
    | .value _ => true | _ => false) = true := by
  decide +kernel

theorem p_b3 : ∃ a, BranchProbe.bprobe b3 t7 = .value a := by
  have h := p_b3_isValue; revert h; cases BranchProbe.bprobe b3 t7 <;> simp

theorem store_b3 : (exactStore k7.ctx b3.map b3.clog.cols).map (fun E => E.atoms ++ b3.clog.toAtoms) =
    some Γ7 := by
  decide +kernel

theorem split_two (c : Nat) : split c 2 = [c - c / 2, c / 2] := by
  unfold split
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h] <;> omega

theorem split_one (c : Nat) : split c 1 = [c] := by simp [split, Nat.mod_one]

/-! ## The round, symbolically in credit and budget -/

theorem refute_b3 (s : List Atom → Verdict) (f : Nat) (hf : 0 < f) :
    refute k7.ctx s f b3 = (solve s f Γ7).all Leaf.isClosed := by
  have hs := store_b3
  unfold refute
  rw [ite_eq_right (by decide), ite_eq_right (by omega)]
  cases h : exactStore k7.ctx b3.map b3.clog.cols with
  | none => rw [h] at hs; cases hs
  | some E => rw [h] at hs; simp only [Option.map_some, Option.some.injEq] at hs; simp only [hs]


/-- The engine's result type on `k7`. -/
abbrev R7 := PResult Cleap.Std.N.L

theorem v_root (s : List Atom → Verdict) (c : Nat) (r : R7) :
    pvisit k7.ctx s 5 t7 (Branch.root, c) r =
      ([(plainB, c - c / 2), (b2, c / 2)], { r with nodes := r.nodes + 1 }) := by
  simp only [pvisit_eq, p_root, kids_root, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.reduceAdd, split_two, prune, fee, refute, precord]
  rfl

theorem v_plain (s : List Atom → Verdict) (x : Nat) (r : R7) {a : Cleap.Std.N.L}
    (ha : BranchProbe.bprobe plainB t7 = .value a) :
    pvisit k7.ctx s 5 t7 (plainB, x) r =
      ([], { r with answers := (⟨a, plainB⟩, x) :: r.answers, nodes := r.nodes + 1 }) := by
  simp only [pvisit_eq, ha, bchildren, precord, refusalOf, prune]
  rfl

theorem v_b3 (s : List Atom → Verdict) (x : Nat) (r : R7) {a : Cleap.Std.N.L}
    (ha : BranchProbe.bprobe b3 t7 = .value a) :
    pvisit k7.ctx s 5 t7 (b3, x) r =
      ([], { r with answers := (⟨a, b3⟩, x) :: r.answers, nodes := r.nodes + 1 }) := by
  simp only [pvisit_eq, ha, bchildren, precord, refusalOf, prune]
  rfl

theorem v_b2 (s : List Atom → Verdict) (x : Nat) (hx : 0 < x) (r : R7) :
    pvisit k7.ctx s 5 t7 (b2, x) r =
      (if refute k7.ctx s (min 5 x) b3 then [] else [(b3, x - min 5 x)],
        { r with nodes := r.nodes + 1, spent := r.spent + min 5 x, calls := r.calls + 1 }) := by
  simp only [pvisit_eq, p_b2, kids_b2, List.length_cons, List.length_nil, Nat.zero_add, split_one,
    prune, precord, refusal_b2]
  have hf : fee 5 b3 x = min 5 x := rfl
  have h0 : ¬ (min 5 x = 0) := by omega
  rw [hf]
  by_cases hr : refute k7.ctx s (min 5 x) b3 = true
  · simp only [hr, ite_true, h0, ite_false]; rfl
  · simp only [hr, ite_false, h0, Bool.false_eq_true]; rfl


theorem pbfs7 (s : List Atom → Verdict) (c k : Nat) (hc : 2 ≤ c) {a a' : Cleap.Std.N.L}
    (ha : BranchProbe.bprobe plainB t7 = .value a) (ha' : BranchProbe.bprobe b3 t7 = .value a') :
    pbfs k7.ctx s 5 t7 c (k + 4) =
      if refute k7.ctx s (min 5 (c / 2)) b3 then
        ⟨[(⟨a, plainB⟩, c - c / 2)], Flags.none, [], 3, min 5 (c / 2), 1⟩
      else ⟨[(⟨a', b3⟩, c / 2 - min 5 (c / 2)), (⟨a, plainB⟩, c - c / 2)], Flags.none, [], 4,
        min 5 (c / 2), 1⟩ := by
  have hx : 0 < c / 2 := by omega
  unfold pbfs
  by_cases hr : refute k7.ctx s (min 5 (c / 2)) b3 = true
  · simp only [gbfs, v_root, v_plain s _ _ ha, v_b2 s _ hx, hr, ite_true, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.append_nil, Nat.zero_add,
      Nat.reduceAdd]
  · simp only [gbfs, v_root, v_plain s _ _ ha, v_b2 s _ hx, v_b3 s _ _ ha', hr, ite_false,
      Bool.false_eq_true, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.append_nil, Nat.zero_add, Nat.reduceAdd]
    cases k <;> simp only [gbfs, List.reverse_nil]

theorem label_plain (s : List Atom → Verdict) (x : Nat) :
    leafLabel k7.ctx s x plainB = some (.witnessed []) := rfl

theorem label_b3 (s : List Atom → Verdict) (x : Nat) :
    leafLabel k7.ctx s x b3 = if (solve s x Γ7).all Leaf.isClosed then none
      else match (solve s x Γ7).findSome? Leaf.modelOf with
        | some m => some (.witnessed (b3.log.expand b3.map m))
        | none => some .unresolved := by
  have hs := store_b3
  unfold leafLabel
  rw [ite_eq_right (by decide)]
  cases h : exactStore k7.ctx b3.map b3.clog.cols with
  | none => rw [h] at hs; cases hs
  | some E => rw [h] at hs; simp only [Option.map_some, Option.some.injEq] at hs; simp only [hs]; rfl

/-- **The round on `k7` when the solver refutes the store at the guard**: exhaustive, with the
plain answer as its only candidate. -/
theorem search7_closed (s : List Atom → Verdict) (c k : Nat) (hc : 2 ≤ c)
    (hs : (solve s (min 5 (c / 2)) Γ7).all Leaf.isClosed = true) :
    ∃ a, (searchP k7.ctx s c 5 t7 (k + 4)).candidates = [⟨⟨a, plainB⟩, .witnessed []⟩] ∧
      (searchP k7.ctx s c 5 t7 (k + 4)).exhaustive = true := by
  obtain ⟨a, ha⟩ := p_plain
  obtain ⟨a', ha'⟩ := p_b3
  have hr : refute k7.ctx s (min 5 (c / 2)) b3 = true := by
    rw [refute_b3 s _ (by omega)]; exact hs
  refine ⟨a, ?_, ?_⟩ <;>
    simp only [searchP, pbfs7 s c k hc ha ha', hr, ite_true, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.filterMap_cons, List.filterMap_nil, label_plain, Option.map_some] <;> rfl

/-- **The round on `k7` when the solver leaves the store at the guard unknown**: not
exhaustive, with an unresolved candidate. -/
theorem search7_unknown (s : List Atom → Verdict) (c k : Nat) (hc : 2 ≤ c)
    (hs : s Γ7 = .unknown) :
    (searchP k7.ctx s c 5 t7 (k + 4)).exhaustive = false ∧
      ∃ x ∈ (searchP k7.ctx s c 5 t7 (k + 4)).candidates, x.label = .unresolved := by
  obtain ⟨a, ha⟩ := p_plain
  obtain ⟨a', ha'⟩ := p_b3
  have hu := solve_of_unknown hs
  have hr : refute k7.ctx s (min 5 (c / 2)) b3 = false := by
    rw [refute_b3 s _ (by omega), hu]; rfl
  have hl : ∀ x, leafLabel k7.ctx s x b3 = some .unresolved := fun x => by
    rw [label_b3, hu]; rfl
  simp only [searchP, pbfs7 s c k hc ha ha', hr, ite_false, Bool.false_eq_true, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.filterMap_cons, List.filterMap_nil,
    label_plain, hl, Option.map_some]
  exact ⟨rfl, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

/-- The closure of the guard's store, at every radius and every positive fuel. -/
theorem solve_interval_Γ7 (j f : Nat) (hf : 0 < f) :
    solve (refSolverC intervalCloser j) f Γ7 = [.closed] := by
  obtain ⟨c, -, hk, hcl⟩ := intervalCloser_closes (Γ := Γ7) (i := 1) (j := 0) (k := 0)
    (a := .eq ⟨[1], 1⟩) (b := .le ⟨[-1], 0⟩) (m := 1) (m' := 1) (u := -1) (l := 0)
    rfl rfl rfl rfl (by decide)
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [solve, solveW, hcl j, hk, ite_true]

/-- With no closer, the box step leaves the guard's store unknown at every radius: its bounds
cross (`lo = 0`, `hi = -1`). -/
theorem refSolver_Γ7 (j : Nat) : refSolverC (fun _ => none) j Γ7 = .unknown := by
  have s1 : single [-1] = some (0, -1) := rfl
  have s2 : single [1] = some (0, 1) := rfl
  have l1 : lowerOf j 0 (.le ⟨[-1], 0⟩) = 0 := by simp only [lowerOf, s1]; rfl
  have l2 : lowerOf j 0 (.eq ⟨[1], 1⟩) = -1 := by simp only [lowerOf, s2]; rfl
  have u1 : upperOf j 0 (.le ⟨[-1], 0⟩) = (j : Int) + 1 := by simp only [upperOf, s1]; rfl
  have u2 : upperOf j 0 (.eq ⟨[1], 1⟩) = -1 := by simp only [upperOf, s2]; rfl
  have hb : badCol j Γ7 0 = true := by
    simp only [badCol, lo, hi, Γ7, List.foldr_cons, List.foldr_nil, l1, l2, u1, u2,
      Bool.or_eq_true, decide_eq_true_eq]
    omega
  simp only [refSolverC, boxStep]
  exact ite_eq_left (List.any_eq_true.mpr ⟨0, List.mem_range.mpr (by decide), hb⟩)

theorem two_pow_ge (j : Nat) (hj : 2 ≤ j) : 4 ≤ 2 ^ j := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) hj
  simpa using this

theorem round7 (closer : List Atom → Option Comb) (j : Nat) (hj : 2 ≤ j) :
    roundI k7.ctx 5 (refSchedule closer) k7.R.run j =
      searchP k7.ctx (refSolverC closer j) (2 ^ j) 5 t7 ((2 ^ j - 4) + 4) := by
  have h4 := two_pow_ge j hj
  have he : 2 ^ j = (2 ^ j - 1) + 1 := by omega
  have hb : (2 ^ j - 4) + 4 = 2 ^ j := by omega
  rw [hb]
  show searchP k7.ctx (refSolverC closer j) (2 ^ j) 5 (k7.L (2 ^ j) Supply.root) (2 ^ j) = _
  rw [he, k7_L_succ, ← he]

/-- **J3.** With the interval closer, every round of `k7` from stage 2 is exhaustive, and its only
candidate is the plain answer, witnessed by the empty model. -/
theorem k7_interval_exhaustive (j : Nat) (hj : 2 ≤ j) :
    ∃ a, (roundI k7.ctx 5 (refSchedule intervalCloser) k7.R.run j).candidates =
        [⟨⟨a, plainB⟩, .witnessed []⟩] ∧
      (roundI k7.ctx 5 (refSchedule intervalCloser) k7.R.run j).exhaustive = true := by
  have h4 := two_pow_ge j hj
  rw [round7 _ j hj]
  apply search7_closed _ _ _ (by omega)
  rw [solve_interval_Γ7 j _ (by omega)]; rfl

/-- **J4** from stage 2: with no closer, no round of `k7` is exhaustive, and each has an
unresolved candidate. -/
theorem k7_noCloser_not_exhaustive_ge2 (j : Nat) (hj : 2 ≤ j) :
    (roundI k7.ctx 5 (refSchedule fun _ => none) k7.R.run j).exhaustive = false ∧
      ∃ x ∈ (roundI k7.ctx 5 (refSchedule fun _ => none) k7.R.run j).candidates,
        x.label = .unresolved := by
  have h4 := two_pow_ge j hj
  rw [round7 _ j hj]
  exact search7_unknown _ _ _ (by omega) (refSolver_Γ7 j)

theorem k7_noCloser_0 :
    (roundI k7.ctx 5 (refSchedule fun _ => none) k7.R.run 0).exhaustive = false := by
  decide +kernel
theorem k7_noCloser_1 :
    (roundI k7.ctx 5 (refSchedule fun _ => none) k7.R.run 1).exhaustive = false := by
  decide +kernel

/-- **J4.** With no closer, no round of `k7` is exhaustive, at any stage. -/
theorem k7_noCloser_never (j : Nat) :
    (roundI k7.ctx 5 (refSchedule fun _ => none) k7.R.run j).exhaustive = false := by
  match j with
  | 0 => exact k7_noCloser_0
  | 1 => exact k7_noCloser_1
  | j + 2 => exact (k7_noCloser_not_exhaustive_ge2 (j + 2) (by omega)).1


/-- **J3 with coverage**: from stage 2 every round with the interval closer is exhaustive, and its
one candidate is the plain answer, witnessed by `[]`, whose branch holds under `σP`. -/
theorem k7_interval_covered : ∀ j, 2 ≤ j →
    ∃ a, (roundI k7.ctx 5 (refSchedule intervalCloser) k7.R.run j).candidates =
        [⟨⟨a, plainB⟩, .witnessed []⟩] ∧
      (roundI k7.ctx 5 (refSchedule intervalCloser) k7.R.run j).exhaustive = true ∧
      plainB.Holds k7.ctx σP :=
  fun j hj => (k7_interval_exhaustive j hj).imp fun _ h => ⟨h.1, h.2, σP_holds7⟩

/-- The first rounds with the interval closer: as with `pairCloser` (`k7_stages`). -/
theorem k7_stages_interval : (List.range 6).map (fun j =>
    let r := roundI k7.ctx 5 (refSchedule intervalCloser) k7.R.run j
    (r.exhaustive, r.candidates.map fun c =>
      (c.answer.branch.log.length, match c.label with | .witnessed m => some m | .unresolved => none))) =
    [(false, []), (false, [(0, some [])]), (true, [(0, some [])]), (true, [(0, some [])]),
     (true, [(0, some [])]), (true, [(0, some [])])] := by
  decide +kernel

/-! ## S5 of step K4: at the default schedule, and the named control -/

/-- **K4 S5.** At the default schedule (the interval closer since step K4), every round of `k7`
from stage 2 is exhaustive and its one candidate is the plain answer, witnessed and holding
under `σP`. -/
theorem k7_default_covered : ∀ j, 2 ≤ j →
    ∃ a, (roundI k7.ctx 5 Cleap.Bridge.defaultSchedule k7.R.run j).candidates =
        [⟨⟨a, plainB⟩, .witnessed []⟩] ∧
      (roundI k7.ctx 5 Cleap.Bridge.defaultSchedule k7.R.run j).exhaustive = true ∧
      plainB.Holds k7.ctx σP :=
  k7_interval_covered

/-- **K4 S5.** The named control (no closer, the default before step K4) is never exhaustive. -/
theorem k7_control_never (j : Nat) :
    (roundI k7.ctx 5 Cleap.Bridge.noCloserSchedule k7.R.run j).exhaustive = false :=
  k7_noCloser_never j

/-- The extremal closer gives the same round from stage 2: `Γ7` closes at every radius and fuel. -/
theorem k7_extremal_exhaustive (j : Nat) (hj : 2 ≤ j) :
    ∃ a, (roundI k7.ctx 5 (refSchedule extremalCloser) k7.R.run j).candidates =
        [⟨⟨a, plainB⟩, .witnessed []⟩] ∧
      (roundI k7.ctx 5 (refSchedule extremalCloser) k7.R.run j).exhaustive = true := by
  have h4 := two_pow_ge j hj
  rw [round7 _ j hj]
  apply search7_closed _ _ _ (by omega)
  unfold solve
  rw [solveW_extremal_eq_interval]
  show (solve (refSolverC intervalCloser j) _ Γ7).all _ = true
  rw [solve_interval_Γ7 j _ (by omega)]; rfl

/-- K4 S4: the default schedule is pinned, so a registered record that names it (`t6`, `e12`,
`call5`, `call6`, `predQ`, `gq`) cannot change its meaning without a failing pin here. -/
theorem default_is_interval : Cleap.Bridge.defaultSchedule = refSchedule intervalCloser := rfl

/--
info: def Cleap.Bridge.defaultSchedule : ISchedule :=
refSchedule intervalCloser
-/
#guard_msgs in #print Cleap.Bridge.defaultSchedule

/--
info: def Cleap.Bridge.noCloserSchedule : ISchedule :=
refSchedule fun x => none
-/
#guard_msgs in #print Cleap.Bridge.noCloserSchedule

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.K7Rounds.k7_interval_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms k7_interval_covered
/-- info: 'Cleap.Tests.K7Rounds.k7_noCloser_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms k7_noCloser_never
/-- info: 'Cleap.Tests.K7Rounds.k7_default_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms k7_default_covered
/-- info: 'Cleap.Tests.K7Rounds.k7_extremal_exhaustive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms k7_extremal_exhaustive

end Cleap.Tests.K7Rounds
