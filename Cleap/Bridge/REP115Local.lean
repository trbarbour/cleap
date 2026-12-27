import Cleap.Bridge.REP96Exact
import Cleap.Bridge.REP97Move
import Cleap.Bridge.REP101Routes
import Cleap.Bridge.REP108Agree

/-!
# Cleap.Bridge.REP115Local: a typed world for an unknown that is drawn in a branch (step REP115, an experiment)

doc/TASK-LEAN-AFTER-1033.md, "REP115"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP115.md. In the common fragment of step
REP101 all unknowns stand in front, so none of their labels moves. An unknown that is drawn in a branch can get another label from
the generator than from the text. Here its typed world and its count follow.

* **`labels_setting`**: a source with any fresh labels has the premises of step REP96's judgement, in the typed world of its
  own draws. So the order of the labels doesn't matter, if program and world have the same one.
* `place`: the bijection of the names, from step REP85's bijection of the labels. **`world_moved`**: the typed world of the
  generator's labels is that of the text, moved. **`count_moved`**: so is all that step REP69's client reports.
* **`late_setting`**: a generated query with the generator's labels has the premises, wherever its unknowns are drawn.
* **`countLate`**: a client that checks the caller's list against the generator's world. **`countLate_exact`**: an accepted and
  exact count is that of the text as the user wrote it.
* `late_common`, **`countLate_common`**: in the common fragment it is step REP91's client.

An unknown of a branch that isn't taken is in the world too, and each answer elsewhere counts for all of its values, as in the
text.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP115

open KicsLean Cleap.REP24 Cleap.REP31 Cleap.REP35 Cleap.REP51 Cleap.REP59 Cleap.REP69
open Cleap.REP13 (Renaming)
open Cleap.REP36 (nodes)
open Cleap.REP37 (widen linked_widen share_widen)
open Cleap.REP76 (reads ways)
open Cleap.REP77 (Fault)
open Cleap.REP85 (renL sites sites_at relabel)
open Cleap.REP91 (joined joined_some refer)
open Cleap.REP96 (Setting Whole lift_whole lift_mono)
open Cleap.REP97 (Inj mv mvL mvW mvCount mvC mvM bit_mv count_mv compare compare_none)
open Cleap.REP101 (LateFollows joined_reads opened_late)

/-- The library's reference bits. -/
abbrev Ref := KicsLean.Bool.L

/-! ## A source with any fresh labels -/

section Labels

/-- **The typed world of a source**: every draw under its label, with its number of alternatives. -/
def worldOf (p : Src 0) : REP51.World := nest (widen (p.draws.map fun d => ([d.1], d.2)))

variable {p : Src 0} (hF : p.Fresh)

theorem world_flat (p : Src 0) : (p.draws.map fun d => ((.prog [d.1], d.2) : ID × Nat)) = p.world .top := rfl

include hF in
theorem draws_nodup : ((widen (p.draws.map fun d => (([d.1] : Supply), d.2))).map Prod.fst).Nodup := by
  unfold widen
  rw [List.map_map, List.map_map]
  exact List.pairwise_map.mpr ((List.pairwise_map.mp hF).imp fun h e => h (List.cons.inj e).1)

include hF in
theorem run_linked (n : Nat) {d : Nat} {D : DecisionMap} (hD : D ∈ levels (p.run n Supply.root) d) :
    REP28.Linked ((p.draws.map fun d => (([d.1] : Supply), d.2)).map fun e => (.prog e.1, e.2)) D := by
  rw [List.map_map]
  exact Src.lift_linked_fresh hF n d D hD

theorem run_good (n : Nat) : KicsLean.Bool.L.Good [] (p.run n Supply.root) := Src.lift_good n p (fun x => x.elim0) []

include hF in
/-- **The search tree fits the typed world**, at every fuel. -/
theorem run_typed (n : Nat) : REP59.Typed (worldOf p) (p.run n Supply.root) where
  nodup := by unfold worldOf; rw [nest_keys]; exact draws_nodup hF
  good := run_good n
  linked d D hD := linked_nest (draws_nodup hF) (REP28.levels_wellScoped (α := Ref) (run_good n) ⟨d, hD⟩)
    (linked_widen (run_linked hF n hD))

include hF in
theorem shares_same (n budget : Nat) (v : Bool) :
    REP51.shares (worldOf p) (occurrences bit v (round (p.run n Supply.root) budget).1.answers) =
      REP24.shares (p.world .top) (occurrences bit v (searchAt p.run n budget).answers) := by
  rw [(searchAt_round p.run n budget).1]
  unfold REP24.shares REP51.shares occurrences
  rw [List.filter_reverse, List.map_reverse, List.sum_reverse]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  obtain ⟨d, hd⟩ := round_nodes (p.run n Supply.root) budget a.map
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mp ha).1)))
  have hl := run_linked hF n hd
  have hs := share_widen _ hl
  rw [List.map_map] at hs
  exact (share_nest (draws_nodup hF) (linked_widen hl)).symm.trans hs

theorem run_reads (hS : p.settled = true) (n b : Nat) : Reads bit (round (p.run n Supply.root) b).1.answers :=
  reads_of_settled (Src.lift_settled hS n) b

include hF in
/-- At every positive fuel the assignments with the value `v` are the ways in which the source gives `v`. -/
theorem run_valued (hS : p.settled = true) (n : Nat) (v : Bool) :
    REP51.valued (worldOf p) (p.run (n + 1) Supply.root) v = p.ways v := by
  have hq := REP36.nodes_enough hF (n + 1) (Nat.le_refl _)
  have h := REP59.valued_between (run_typed hF (n + 1)) (nodes p) (run_reads hS (n + 1) _) v
  have hq' := hq
  rw [(searchAt_round p.run (n + 1) (nodes p)).2.2] at hq'
  have hq' : (round (p.run (n + 1) Supply.root) (nodes p)).2 = [] := by
    cases e : (round (p.run (n + 1) Supply.root) (nodes p)).2 with
    | nil => rfl
    | cons => rw [e] at hq'; cases hq'
  unfold REP59.between REP59.bounds at h
  rw [hq'] at h
  exact (Nat.le_antisymm h.2 h.1).trans ((shares_same hF (n + 1) (nodes p) v).trans (Src.count_ways hF hS hq v).symm)

/-- The source as a program that refines with fuel. -/
def runs (p : Src 0) : Refining Ref := ⟨p.run, fun _ h => lift_mono _ h p fun x => x.elim0⟩

include hF in
/-- **Any fresh labels will do**: the source has the premises of step REP96's judgement in the typed world of its draws. -/
theorem labels_setting (hS : p.settled = true) : Setting (worldOf p) bit (runs p) p.ways where
  typed := run_typed hF
  reads := run_reads hS
  reached n := ⟨n + 1, Nat.le_succ n, run_valued hF hS n⟩

end Labels

/-! ## The generator's labels -/

section Move

variable (r : Raw 0)

/-- **The bijection of the names**, at the root: `[k]` goes to where the generator puts the label `k`. Longer names stay. -/
def place : Renaming := sites .root r.move

theorem place_label (k : Nat) : (place r).to [k] = [r.move.to k] := sites_at Supply.root r.move k

theorem place_inj : Inj (place r).to := fun _ _ h => (place r).inj h

/-- **The typed world of the generator's labels is the text's, moved.** -/
theorem world_moved : worldOf (r.late 0).1 = mvW (place r).to (worldOf r.label) := by
  unfold worldOf nest widen mvW
  rw [REP85.late_move, REP85.relabel_draws]
  simp only [List.map_map]
  exact List.map_congr_left fun d _ => Prod.ext (place_label r d.1).symm rfl

/-- To move all names with a bijection, or with its function, is the same. -/
theorem renL_mvL (ρ : Renaming) (t : Ref) : renL ρ t = mvL ρ.to t := by
  have one : ∀ i : ID, REP13.ren ρ i = mv ρ.to i := fun i => REP97.ren_mv rfl
  have cons : ∀ c : Constraint, REP13.renC ρ c = mvC ρ.to c := fun c => by
    cases c with
    | bind bs => exact congrArg Constraint.bind (REP97.renM_mv fun _ _ => rfl)
    | atom a => simp only [REP13.renC, REP13.renA, mvC, one]
  induction t with
  | false | true | fail | cut => rfl
  | hole i => exact congrArg KicsLean.Bool.L.hole (one i)
  | choice i ars alts ih => simp only [renL, mvL, one, ih]
  | guard g c x ih => simp only [renL, mvL, one, cons, ih]

/-- **All that step REP69's client reports moves in the same way**, at every fuel and budget: the numbers, flags and costs are
equal, and the answers have moved names. -/
theorem count_moved (n budget : Nat) : count (worldOf (r.late 0).1) bit r.lateRun n budget =
    mvCount (place r).to (count (worldOf r.label) bit r.run n budget) := by
  rw [world_moved]
  exact count_mv (place_inj r) _ bit_mv ((REP85.late_trans r n Supply.root).trans (renL_mvL _ _)) budget

end Move

/-! ## A generated query -/

section Query

variable {q : Program _root_.Bool.L} {o : Option (Raw 0)}

/-- **The typed world of a query with the generator's labels.** -/
def lateWorldOf (o : Option (Raw 0)) : REP51.World := o.elim [] fun r => worldOf (r.given.late 0).1

theorem late_run {r : Raw 0} (h : REP85.Late _root_.Bool.L.refIso q r) : refer q = (r.late 0).1.run :=
  funext fun n => funext fun s => (h n s).trans (congrArg Prod.fst (REP85.lateTrans_eq (.at s) n r nobody 0))

theorem late_ways (r : Raw 0) (v : Bool) : (r.late 0).1.ways v = r.ways v := by
  rw [← REP35.ways_erase, REP85.late_move, REP85.erase_relabel]; exact congrArg (Raw.ways · v) (r.erase_alloc 0)

theorem late_settled (r : Raw 0) : (r.late 0).1.settled = r.settled := by
  rw [← REP35.settled_erase, REP85.late_move, REP85.erase_relabel]; exact congrArg Raw.settled (r.erase_alloc 0)

/-- The query as a program that refines with fuel. -/
def lateRefined (h : LateFollows q o) : Refining Ref where
  run := refer q
  refines s hn := by
    obtain ⟨r, _, h⟩ := h
    rw [late_run h]; exact (runs _).refines s hn

/-- **A generated query with the generator's labels has the premises of the judgement**, wherever its unknowns are drawn. The
premises here are the agreement with the text, and the reader's check. -/
theorem late_setting (h : LateFollows q o) (hS : reads o = true) :
    Setting (lateWorldOf o) bit (lateRefined h) (ways o) := by
  have h' := h
  obtain ⟨r, rfl, hr⟩ := h'
  have hw : (r.given.late 0).1.ways = ways (some r) := funext fun v => (late_ways r.given v).trans (r.given_ways v)
  have S := labels_setting (REP85.late_fresh r.given) ((late_settled r.given).trans hS)
  have e : lateRefined h = runs (r.given.late 0).1 := by
    unfold lateRefined runs; congr 1; exact late_run hr
  rw [e, ← hw]; exact S

/-- From fuel 1 on no match is cut. -/
theorem no_cut (h : LateFollows q o) (W : REP51.World) (n budget : Nat) :
    (count W bit (refer q) (n + 1) budget).reply.flags.narrowingCut = false := by
  obtain ⟨k, _, hr, _⟩ := count_spec W bit (refer q) (n + 1) budget
  obtain ⟨r, rfl, hq⟩ := h
  rw [hr]
  refine Whole.search (P := refer q) ?_ k
  rw [late_run hq]; exact lift_whole _ n _ fun x => x.elim0

/-! ## The client -/

/-- Why a count is refused: there is no text, nothing reads its result, or the list of unknowns isn't the generator's. -/
inductive Refusal
  | text
  | unread
  | world (f : Fault)
  deriving DecidableEq

/-- **The client**, for a list of unknowns from its caller. It searches with the fuel `n + 1`, as in step REP91. -/
def countLate (q : Program _root_.Bool.L) (o : Option (Raw 0)) (W : REP51.World) (n budget : Nat) : Except Refusal Count :=
  if o.isNone then .error .text
  else if reads o then match compare (lateWorldOf o) W with
    | some f => .error (.world f)
    | none => .ok (count W bit (refer q) (n + 1) budget)
  else .error .unread

variable {W : REP51.World} {n budget : Nat} {c : Count}

theorem compare_self (V : REP51.World) : compare V V = none := by
  unfold REP97.compare
  have h : V.find? (fun e => !V.contains e) = none := List.find?_eq_none.mpr fun e he => by
    rw [List.contains_iff_mem.mpr he]; exact Bool.false_ne_true
  rw [h]; exact ite_eq_left rfl

/-- **When it accepts, and what it says then.** -/
theorem countLate_iff : countLate q o W n budget = .ok c ↔
    o.isSome = true ∧ reads o = true ∧ W = lateWorldOf o ∧ c = count (lateWorldOf o) bit (refer q) (n + 1) budget := by
  unfold countLate
  cases o with
  | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | some r =>
    show (if reads (some r) = true then _ else _) = _ ↔ _
    split
    · next hS =>
      constructor
      · intro h
        split at h
        · cases h
        · next hc => cases compare_none hc; exact ⟨rfl, hS, rfl, (Except.ok.inj h).symm⟩
      · rintro ⟨_, _, rfl, rfl⟩
        rw [compare_self]
    · next hS => exact ⟨fun h => (nomatch h), fun h => absurd h.2.1 hS⟩

/-- **An accepted and exact count is that of the text as the user wrote it**, at every positive fuel and budget. -/
theorem countLate_exact (h : LateFollows q o) (hc : countLate q o W n budget = .ok c) (he : c.exact = true) (v : Bool) :
    c.low v = ways o v := by
  obtain ⟨_, hS, _, rfl⟩ := countLate_iff.mp hc
  exact REP108.clean_run (late_setting h hS) (n + 1) budget he (no_cut h _ n budget) v

/-- **From the text's node bound on it is exact**: nothing waits. -/
theorem countLate_enough (h : LateFollows q o) (hS : reads o = true) (n : Nat) (hb : REP76.nodes o ≤ budget) :
    ∃ c, countLate q o (lateWorldOf o) n budget = .ok c ∧ c.exact = true := by
  refine ⟨_, countLate_iff.mpr ⟨?_, hS, rfl, rfl⟩, ?_⟩
  · obtain ⟨r, rfl, _⟩ := h; rfl
  · obtain ⟨r, rfl, hr⟩ := h
    have e : refer q = r.given.lateRun := funext fun n => funext fun s => hr n s
    show (count (worldOf (r.given.late 0).1) bit (refer q) (n + 1) budget).exact = true
    rw [e, count_moved]
    show (count (worldOf r.given.label) bit r.given.run (n + 1) budget).exact = true
    obtain ⟨k, _, _, _, hw, hd, _⟩ := count_spec (worldOf r.given.label) bit r.given.run (n + 1) budget
    refine beq_iff_eq.mpr (hd.elim id fun hk => ?_)
    subst hk
    have he : (searchAt r.given.run (n + 1) k).flags.budgetCut = false :=
      Raw.enough _ _ (by rw [r.given_nodes]; exact hb)
    rw [(searchAt_round _ _ _).2.2] at he
    rw [hw]
    show REP59.mass _ (round (r.given.run (n + 1) Supply.root) k).2 = 0
    cases e : (round (r.given.run (n + 1) Supply.root) k).2 with
    | nil => rfl
    | cons => rw [e] at he; cases he

/-! ## The common fragment -/

/-- **In the common fragment the world stays**: it is that of the typed text. -/
theorem late_common {p : REP91.Typed} (hp : joined o = some p) : lateWorldOf o = REP77.world 0 (REP91.bits p.1) := by
  obtain ⟨r, rfl, hr⟩ := joined_some hp
  obtain ⟨j, hj, hd⟩ := REP91.opened_draws _ hr
  have bits : ∀ n k, REP77.world k (REP91.bits n) = (List.range' k n).map fun j => ([j], bitTy) := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun k => congrArg (([k], bitTy) :: ·) (ih (k + 1))
  show nest (widen ((r.given.late 0).1.draws.map fun d => ([d.1], d.2))) = _
  rw [opened_late _ 0 hr, hd, bits, hj, Nat.zero_add]
  unfold nest widen
  simp only [List.map_map]
  rfl

/-- **There the client is that of step REP91**: it accepts the same lists, and says the same. -/
theorem countLate_common {p : REP91.Typed} (hp : joined o = some p) :
    countLate q o W n budget = .ok c ↔ REP91.countQuery q o W n budget = .ok c := by
  rw [countLate_iff, late_common hp]
  unfold REP91.countQuery
  rw [hp]
  dsimp only
  have hS := joined_reads hp
  have hs : o.isSome = true := by obtain ⟨r, rfl, _⟩ := joined_some hp; rfl
  cases ha : REP77.audit p.2 W with
  | some f =>
    refine ⟨fun h => ?_, fun h => (nomatch h)⟩
    rw [(REP77.audit_iff p.2 W).mpr h.2.2.1] at ha
    cases ha
  | none =>
    cases (REP77.audit_iff p.2 W).mp ha
    exact ⟨fun h => congrArg Except.ok h.2.2.2.symm, fun h => ⟨hs, hS, rfl, (Except.ok.inj h).symm⟩⟩

end Query

end Cleap.REP115
