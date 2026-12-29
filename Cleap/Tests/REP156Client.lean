import Cleap.Bridge.REP156Runs
import Cleap.Tests.REP144Client
import Cleap.Tests.REP156Queries

/-!
# Cleap.Tests.REP156Client: generated queries that draw a pair, against their failing paths (step REP156)

doc/TASK-LEAN-AFTER-1314.md, "REP156"; `Cleap/Bridge/REP156Pairs.lean`, `Cleap/Bridge/REP156Runs.lean`;
doc/reports/REPORT-REP156.md.

1. **Agreement**: seven generated programs are the terms of their queries, label for label.
2. **Direct counts against the paths**: a shared projection, a match on the pair, indirect conflicts, a live branch.
3. **The two fuels**: which of them cut, and where they agree.
4. A cut at fuel 0, and a spent budget.
5. **2 ^ 19 assignments**, of which 2 ^ 16 differ only in bits that nobody reads.
6. The controls: equalities in another order, other labels, a cut taken for a failure.
-/

namespace Cleap.Tests.REP156Client

open Cleap.REP41 (Ty Var)
open Cleap.REP51 (size record bitTy)
open Cleap.REP59 (mass)
open Cleap.REP76 (isTest)
open Cleap.REP77 (Ctx Src world inputs)
open Cleap.REP107 (meaning Dead Never Point)
open Cleap.REP123 Cleap.REP156
open KicsLean (Decision ID Program Sem)
open Cleap.REP144 (depth failures fueled gives)
open Cleap.Tests.REP144Client (Said)
open Cleap.Tests.REP144Queries Cleap.Tests.REP156Queries

/-- Proves that a generated program follows a query, by the rules, one for each constructor of the query. The bodies of the
program's matches on a bit and on a pair are given. -/
macro "follow" "[" gs:ident,* "]" "[" ms:ident,* "]" : tactic => do
  let mut step ← `(tactic| first
    | exact .ret true | exact .ret false | exact .fail | refine .same ?_ | refine .ensure ?_
    | refine .is (b := true) ?_ | refine .is (b := false) ?_)
  for g in gs.getElems do
    let (M, G) := (Lean.mkIdent (g.getId ++ `L), Lean.mkIdent (g.getId ++ `G))
    step ← `(tactic| first | $step:tactic | refine .test (M := $M) (isTest $G) ?_ ?_)
  for m in ms.getElems do
    step ← `(tactic| first | $step:tactic | refine .split (M := $(Lean.mkIdent (m.getId ++ `L))) (fun n f i => by
      rcases n with _ | _ | n <;> exact congrArg (_root_.Bool.L.choice i [2]) (funext fun | 0 => rfl | _ + 1 => rfl)) ?_)
  `(tactic| (intro n s; repeat' $step:tactic))

/-! ## The queries -/

/-- The names of the unknowns, from the first on. -/
abbrev v0 {Γ : Ctx} {t : Ty .type} : Var (t :: Γ) t := .z
abbrev v1 {Γ : Ctx} {t u : Ty .type} : Var (u :: t :: Γ) t := .s .z
abbrev v2 {Γ : Ctx} {t u v : Ty .type} : Var (v :: u :: t :: Γ) t := .s v1
abbrev v3 {Γ : Ctx} {t u v w : Ty .type} : Var (w :: v :: u :: t :: Γ) t := .s v2

def twiceQ : Query [bitTy, pairTy, pairTy] :=
  .test (.fst v1) (.is (.fst v1) true (.test (.snd v1) (.ret true) .fail)) (.same (.fst v1) (.snd v1) (.ret false))
/-- Below the match on the pair its bits are the first two names. **The generator takes `p.1` there for the first of them**, so it
doesn't ask for the pair again. -/
def openedQ : Query [pairTy] := .split v0 (.same (.bit v0) (.bit v1) (.test (.bit v0) (.ret true) (.ret false)))
/-- The conflict, with more unknowns that nobody reads. -/
def conflictQ (Γ : Ctx) : Query (bitTy :: pairTy :: Γ) := .test (.bit v0) (.test (.snd v1) (.ret true) (.ret false))
  (.same (.fst v1) (.snd v1) (.is (.fst v1) true (.is (.snd v1) false (.ret true))))
def exchangedQ : Query [bitTy, pairTy] := .test (.bit v0) (.test (.snd v1) (.ret true) (.ret false))
  (.is (.fst v1) true (.same (.fst v1) (.snd v1) (.is (.snd v1) false (.ret true))))
/-- `clash` (`last := false`) and `live` (`last := true`) of step REP144. -/
def chainQ (last : Bool) : Query [bitTy, pairTy, pairTy, pairTy] := .test (.bit v0) (.test (.snd v1) (.ret true) (.ret false))
  (.same (.fst v1) (.fst v2) (.same (.fst v2) (.fst v3) (.is (.fst v1) true (.is (.fst v3) last (.ret true)))))

/-! ## Agreement -/

/-- **One rule for each constructor of the query.** A wrong place, label or order would leave a goal open. -/
theorem twice_follows : Follows twice.L twiceQ := by follow [twice.M1] []
theorem opened_follows : Follows opened.L openedQ := by follow [opened.M2] [opened.M1]
theorem conflict_follows : Follows conflict.L (conflictQ []) := by follow [conflict.M1, conflict.M2] []
theorem exchanged_follows : Follows exchanged.L exchangedQ := by follow [exchanged.M1, exchanged.M2] []
theorem wide_follows : Follows wide.L (conflictQ (List.replicate 8 pairTy)) := by follow [wide.M1, wide.M2] []
theorem clash_follows : Follows clash.L (chainQ false) := by follow [clash.M1, clash.M2] []
theorem live_follows : Follows live.L (chainQ true) := by follow [live.M1, live.M2] []

/-! ## Direct counts against the paths -/

/-- The assignments; the inputs with `true`, `false` and no value, **counted one by one by the meaning of the query**; and the
failures by the paths of its text. -/
def books {Γ : Ctx} (b : Query Γ) : Nat × Nat × Nat × Nat × Nat :=
  let by_hand v := (inputs Γ).countP fun ρ => decide (b.eval ρ = v)
  (size (world 0 Γ) [], by_hand (some true), by_hand (some false), by_hand none, mass (world 0 Γ) (failures b.src))

theorem counts_paths : books twiceQ = (32, 8, 8, 16, 16) ∧ books openedQ = (4, 1, 1, 2, 2) ∧
    books (conflictQ []) = (8, 2, 2, 4, 4) ∧ books exchangedQ = (8, 2, 2, 4, 4) ∧
    books (chainQ false) = (128, 32, 32, 64, 64) ∧ books (chainQ true) = (128, 40, 32, 56, 56) := by decide +kernel

abbrev root (k : Nat) : ID := .prog [k]
abbrev fst (k : Nat) : ID := .arg 0 (root k)
abbrev snd (k : Nat) : ID := .arg 1 (root k)
abbrev is (i : ID) (v : Bool) : ID × Decision := (i, .ctor v.toNat 0)
abbrev two (k : Nat) : ID × Decision := (root k, .ctor 0 2)

/-- **A shared projection is one place.** Its paths have `p.1` once, and nothing about `_u` and `_w`. -/
theorem twice_paths : failures twiceQ.src =
    [[is (snd 1) true, is (fst 1) false, two 1], [is (snd 1) false, is (fst 1) true, two 1]] := by decide +kernel

/-- **An indirect conflict is one path**, for both orders of its equalities. -/
theorem conflict_paths : failures (conflictQ []).src = [[is (root 0) false]] ∧ failures exchangedQ.src = [[is (root 0) false]] ∧
    failures (chainQ false).src = [[is (root 0) false]] := by decide +kernel

/-- **The live branch has the five paths that step REP144 found** in a text written by hand. That one opens each pair once, and
this one at each projection. -/
theorem hand_paths : failures (chainQ true).src = failures Cleap.Tests.REP144Client.liveT := by
  rw [Cleap.Tests.REP144Client.live_paths]; decide +kernel

/-! ## The two fuels -/

/-- For how many assignments the generated program and its text say the same, with the generator's fuel `n` and the text's `m`. -/
def alike {Γ : Ctx} {q : Program REP76.Own} {b : Query Γ} (h : Follows q b) (n m : Nat) : Nat :=
  (REP41.all (record (world 0 Γ))).countP fun x => meaning (generated h) n x == meaning (fueled b.src) m x

/-- **The generator's fuel 1 is the text's 7.** There are 8 assignments. At fuel 0 the generator says `cut` for all of them, as
the text does at fuel 0. From 1 on they agree at the depth of the text, and more fuel changes nothing. -/
theorem fuel_table : depth (conflictQ []).src = 7 ∧
    [0, 1, 2].map (fun n => [0, 3, 6, 7, 8].map (alike conflict_follows n)) =
      [[8, 2, 1, 0, 0], [0, 6, 7, 8, 8], [0, 6, 7, 8, 8]] := by decide +kernel

/-! ## Incomplete runs -/

/-- Whether a match was cut and whether the budget was spent, the intervals of `true` and `false`, and whether they are exact. -/
def says {Γ : Ctx} {q : Program REP76.Own} {b : Query Γ} (h : Follows q b) (n budget : Nat) : Said :=
  let i := queryInterval h n budget
  let f := (REP69.count (world 0 Γ) REP31.bit (generated h).run n budget).reply.flags
  ⟨f.narrowingCut, f.budgetCut, (i.low true, i.high true), (i.low false, i.high false), i.exact?.isSome⟩

/-- **A cut** at fuel 0, and none at fuels 1 and 2. Then **a spent budget**, with enough fuel: 6, 7, 8 and 12 nodes. In each row the
56 failures are already taken off. -/
theorem live_rows : [0, 1, 2].map (says live_follows · 200) =
      [⟨true, false, (0, 72), (0, 72), false⟩, ⟨false, false, (40, 40), (32, 32), true⟩,
        ⟨false, false, (40, 40), (32, 32), true⟩] ∧
    [6, 7, 8, 12].map (says live_follows 1 ·) =
      [⟨false, true, (0, 72), (0, 72), false⟩, ⟨false, true, (0, 40), (32, 72), false⟩,
        ⟨false, true, (32, 40), (32, 40), false⟩, ⟨false, false, (40, 40), (32, 32), true⟩] := by decide +kernel

-- **The nodes aren't the same**: at 12 the text isn't done yet, since its `(x =:= true)` is a match and not an equality. So the
-- agreement is about what the two mean, not about their searches. (A check by evaluation, no proof.)
#guard [12, 13].map (REP144.counted (chainQ true).src 9 · true) = [32, 40]
#guard [11, 12].map (counted live_follows 1 · true) = [32, 40]

/-! ## Unknowns that nobody reads -/

abbrev Wide : Ctx := bitTy :: pairTy :: List.replicate 8 pairTy

/-- **One path for half of 2 ^ 19 assignments**, and exact counts. -/
theorem wide_rows : size (world 0 Wide) [] = 2 ^ 19 ∧ failures (conflictQ (List.replicate 8 pairTy)).src = [[is (root 0) false]] ∧
    mass (world 0 Wide) (failures (conflictQ (List.replicate 8 pairTy)).src) = 2 ^ 18 ∧
    [0, 1].map (says wide_follows · 200) =
      [⟨true, false, (0, 2 ^ 18), (0, 2 ^ 18), false⟩, ⟨false, false, (2 ^ 17, 2 ^ 17), (2 ^ 17, 2 ^ 17), true⟩] := by decide +kernel

/-! ## The controls -/

/-- The place that the first equality of the first branch gives to another one, if it does. -/
def firstAlias : REP156.Ref → Option (ID × ID)
  | .choice _ _ alts => firstAlias (alts 0)
  | .guard g (.bind ((_, .alias j) :: _)) _ => some (g, j)
  | _ => none

/-- **Equalities in another order are refused**, although all counts and paths are the same. -/
theorem order_refused : ¬ Follows conflict.L exchangedQ := fun h => by
  have := congrArg firstAlias (h 1 KicsLean.Supply.root)
  exact absurd this (by decide +kernel)

/-- **Labels from another start are refused.** -/
theorem label_refused : ¬ Follow 1 KicsLean.Supply.root (tops KicsLean.Supply.root) (conflictQ []) (conflict.L 1 KicsLean.Supply.root) 3 :=
  fun h => absurd (congrArg firstAlias h) (by decide +kernel)

/-- **A cut isn't a failure.** At fuel 0 everything is cut, and an assignment with a value has it at fuel 1. -/
theorem cut_isnt_failure : ∃ x : Point (world 0 [bitTy, pairTy]), meaning (generated conflict_follows) 0 x = .cut ∧
    ¬ Never (world 0 [bitTy, pairTy]) (generated conflict_follows) x := by
  have h : ((REP41.all (record (world 0 [bitTy, pairTy]))).any fun x =>
      meaning (generated conflict_follows) 0 x == .cut && (gives (conflictQ []).src x).isSome) = true := by decide +kernel
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hx
  refine ⟨x, eq_of_beq h₁, fun hn => ?_⟩
  rw [(never_query conflict_follows x).mp hn] at h₂; cases h₂

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP156.src_eval' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.REP156.src_eval
/-- info: 'Cleap.REP156.run_sem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP156.run_sem
/-- info: 'Cleap.REP156.fuels_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP156.fuels_agree
/-- info: 'Cleap.REP156.never_query' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP156.never_query
/-- info: 'Cleap.REP156.left_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP156.left_open
/-- info: 'Cleap.REP156.queryInterval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP156.queryInterval
/-- info: 'Cleap.Tests.REP156Client.twice_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP156Client.twice_follows
/-- info: 'Cleap.Tests.REP156Client.opened_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP156Client.opened_follows
/-- info: 'Cleap.Tests.REP156Client.wide_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP156Client.wide_rows

end Cleap.Tests.REP156Client
