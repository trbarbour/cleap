import Cleap.Bridge.REP116Place
import Cleap.Tests.REP106Client

/-!
# Cleap.Tests.REP116Client: generated callers below the root (step REP116)

doc/TASK-LEAN-AFTER-1033.md (#1147), "REP116"; `Cleap/Bridge/REP116Place.lean`; doc/reports/REPORT-REP116.md. The
callers are those of `Cleap/Tests/REP106Client.lean`, and this module imports them.

1. Names: where one call is only a move, and where it isn't. The first probes.
2. Judgements at the root and below it, for two calls, one shared result, and draws around a call.
3. **The controls**: worlds of another place or of the longer text, for which the client of step REP69 calls wrong
   numbers exact; fuel zero, for the caller and for the definition alone; a small budget; an unread result.
-/

namespace Cleap.Tests.REP116Client

open Cleap.REP31 (bit nobody Names)
open Cleap.REP35 (Raw)
open Cleap.REP51 (World bitTy)
open Cleap.REP56 (Body)
open Cleap.REP69 (Count count)
open Cleap.REP76 (Follows ofTm ways reads nodes)
open Cleap.REP96 (Known Setting refer)
open Cleap.REP97 (mvL mvW mv behind compare)
open Cleap.REP106 (Called outer names sizes)
open Cleap.REP116
open Cleap.Tests.REP106Client hiding counted
open Cleap.Tests.REP106Queries
open KicsLean (Program Supply)

/-! ## Names -/

/-- **One call is a move**: if all draws are in one call, the caller is its longer text one place further down. This
holds for one use of the result and for two. -/
theorem call_is_move (n : Nat) (s : Supply) :
    outer raws n n oneB s = mvL (behind (0 :: s)) ((oneB.inline raws).run n Supply.root) ∧
      outer raws n n sharedB s = mvL (behind (0 :: s)) ((sharedB.inline raws).run n Supply.root) := by
  have go : ∀ r : Raw 0, mvL (behind (0 :: s)) (r.run n Supply.root) = (r.trans (.at (0 :: s)) n nobody 0).1 := fun r =>
    closed_mv (ι := .top) (Cleap.REP97.behind_inj _) r (fun _ _ => rfl) n
  exact ⟨(single (by decide) n s).trans (go _).symm, (single (by decide) n s).trans (go _).symm⟩

/-- The names of the choices on the way of `true`. -/
def trail : KicsLean.Bool.L → List Supply
  | .choice i _ alts => i.root :: trail (alts 1)
  | _ => []

/-- The two names of each caller at the root, and at the place `[7, 4]`. Two calls have two, one shared result has
one. -/
theorem trails : trail (outer raws 1 1 twoB .root) = [[0, 0], [0, 1]] ∧
    trail (outer raws 1 1 sharedB .root) = [[0, 0]] ∧
    trail (outer raws 1 1 twoB [7, 4]) = [[0, 0, 7, 4], [0, 1, 7, 4]] ∧
    trail (outer raws 1 1 sharedB [7, 4]) = [[0, 0, 7, 4]] ∧
    trail ((twoB.inline raws).run 1 .root) = [[0], [1]] := by decide +kernel

/-- **Two calls aren't a move**: no path behind the names of the longer text gives those of `two`. So the path map of
step REP106 is needed. -/
theorem two_not_move (t : Supply) : mvL (behind t) ((twoB.inline raws).run 1 .root) ≠ outer raws 1 1 twoB .root := by
  intro h
  have h : [behind t [0], behind t [1]] = [[0, 0], [0, 1]] := (congrArg trail h).trans trails.1
  have h₀ : 0 :: t = [0, 0] := (List.cons.inj h).1
  have h₁ : 1 :: t = [0, 1] := (List.cons.inj (List.cons.inj h).2).1
  exact absurd (List.cons.inj h₁).1 (by decide)

/-- What a probe asks for, or the value that it finds. -/
def asks : KicsLean.Probe KicsLean.Bool.L → Option (Supply ⊕ Bool)
  | .need i _ => some (.inl i.root)
  | .value .true => some (.inr true)
  | .value .false => some (.inr false)
  | _ => none

/-- **The probes** of two calls and of one shared result, below the root. Both ask for the first call by its name
there. After `true` the two calls ask for the second one, and the shared result is known. A decision under the name
that the first call has at the root is ignored. -/
theorem probes : (∀ s : Supply, asks (KicsLean.Bool.L.probe [] (outer raws 1 1 twoB s)) = some (.inl (0 :: 0 :: s))) ∧
    (∀ s : Supply, asks (KicsLean.Bool.L.probe [] (outer raws 1 1 sharedB s)) = some (.inl (0 :: 0 :: s))) ∧
    asks (KicsLean.Bool.L.probe [(.prog [0, 0, 7], .ctor 1 0)] (outer raws 1 1 twoB [7])) = some (.inl [0, 1, 7]) ∧
    asks (KicsLean.Bool.L.probe [(.prog [0, 0, 7], .ctor 1 0)] (outer raws 1 1 sharedB [7])) = some (.inr true) ∧
    asks (KicsLean.Bool.L.probe [(.prog [0, 0], .ctor 1 0)] (outer raws 1 1 sharedB [7])) = some (.inl [0, 0, 7]) :=
  ⟨fun _ => rfl, fun _ => rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Judgements -/

section Judge

variable {p : Body 5 0} {q : Program _root_.Bool.L} {o : Option (Raw 0)}

/-- The answer of step REP96, and the counts of `true` and `false`. -/
def judged (h : Called q raws p) (ho : o.map Raw.given = some (p.inline raws)) (hS : reads o = true) (s : Supply)
    (n budget : Nat) : Known × Nat × Nat :=
  let j := callerJudge h ho hS s n budget
  (j.known, j.low true, j.low false)

/-- **At every place, positive fuel and budget from the bound on** the answer is `justified`, with the numbers of the
text. -/
theorem judged_all (h : Called q raws p) (ho : o.map Raw.given = some (p.inline raws)) (hS : reads o = true)
    (s : Supply) (n : Nat) {budget : Nat} (hb : nodes o ≤ budget) :
    judged h ho hS s (n + 1) budget = (.justified, ways o true, ways o false) := by
  have hj := caller_enough h ho hS s n budget hb
  have hl := Cleap.REP96.Judged.low_justified _ hj
  exact Prod.ext hj (Prod.ext (hl true) (hl false))

end Judge

/-- **Two calls and one shared result**, at every place. -/
theorem two_judged (s : Supply) (n : Nat) : judged two_called (o := twoS) rfl rfl s (n + 1) 7 = (.justified, 1, 3) :=
  judged_all _ _ _ s n (by decide)
theorem shared_judged (s : Supply) (n : Nat) :
    judged shared_called (o := sharedS) rfl rfl s (n + 1) 3 = (.justified, 1, 1) := judged_all _ _ _ s n (by decide)
/-- Draws of its own before and after the call, and a match inside the definition that needs fuel. -/
theorem mix_judged (s : Supply) (n : Nat) : judged mix_called (o := mixS) rfl rfl s (n + 1) 31 = (.justified, 6, 10) :=
  judged_all _ _ _ s n (by decide)

/-- The same by running the client, at the root and at two other places. -/
theorem judged_runs : judged two_called (o := twoS) rfl rfl .root 1 7 = (.justified, 1, 3) ∧
    judged two_called (o := twoS) rfl rfl [7, 4] 1 7 = (.justified, 1, 3) ∧
    judged shared_called (o := sharedS) rfl rfl [7, 4] 1 3 = (.justified, 1, 1) ∧
    judged mix_called (o := mixS) rfl rfl [2] 1 31 = (.justified, 6, 10) := by decide +kernel

/-! ## What the checked client says -/

/-- Exact or not, and the counts, if the client accepts the world. -/
def says (p : Body 5 0) (q : Program _root_.Bool.L) (s : Supply) (W : World) (budget : Nat) :
    Option (Bool × Nat × Nat) :=
  match countCaller raws p q s W 0 budget with
  | .ok c => some (c.exact, c.low true, c.low false)
  | .error _ => none
/-- Why it refuses. -/
def fault (p : Body 5 0) (q : Program _root_.Bool.L) (s : Supply) (W : World) : Option Cleap.REP77.Fault :=
  match countCaller raws p q s W 0 31 with
  | .ok _ => none
  | .error e => some e

/-- What the client of step REP69 says of a world that it is given: `exact`, whether a match was cut, and the counts.
-/
def believes (P : Program Cleap.REP96.Ref) (W : World) (n budget : Nat) : (Bool × Bool) × Nat × Nat :=
  let c := count W bit P n budget
  ((c.exact, c.reply.flags.narrowingCut), c.low true, c.low false)

def world (l : List Supply) : World := l.map (·, bitTy)

/-- The callers' worlds, at the root and below it. -/
theorem worlds : callerWorld raws twoB .root = world [[0, 0], [0, 1]] ∧
    callerWorld raws twoB [7, 4] = world [[0, 0, 7, 4], [0, 1, 7, 4]] ∧
    callerWorld raws sharedB [7, 4] = world [[0, 0, 7, 4]] ∧
    callerWorld raws mixB [2] = world [[0, 2], [0, 1, 2], [1, 1, 2], [2, 2]] := by decide +kernel

theorem accepted : says twoB two.L [7, 4] (world [[0, 0, 7, 4], [0, 1, 7, 4]]) 7 = some (true, 1, 3) ∧
    says sharedB shared.L [7, 4] (world [[0, 0, 7, 4]]) 3 = some (true, 1, 1) := by decide +kernel

/-! ## Stale worlds -/

/-- **The caller's world of another place.** The client of step REP69 says `exact`, and no match was cut, but the
numbers are wrong: 4 and 8 for 1 and 3. The checked client refuses, and names the first unknown that is missing. -/
theorem stale_place : believes (startAt two.L [7, 4]) (callerWorld raws twoB .root) 1 7 = ((true, false), 4, 8) ∧
    fault twoB two.L [7, 4] (callerWorld raws twoB .root) = some (.missing [0, 0, 7, 4] bitTy) ∧
    fault twoB two.L [7, 4] (callerWorld raws twoB [7]) = some (.missing [0, 0, 7, 4] bitTy) := by
  decide +kernel

/-- **The world of the longer text at the right place**, so without the caller's path map. -/
theorem stale_names :
    believes (startAt shared.L [7]) (textWorld (.at [7]) (sharedB.inline raws)) 1 3 = ((true, false), 2, 2) ∧
    fault sharedB shared.L [7] (textWorld (.at [7]) (sharedB.inline raws)) = some (.missing [0, 0, 7] bitTy) := by
  decide +kernel

/-- **The world of `shared` for `two`**: one unknown is missing, and `false` is counted twice where there are three
ways. -/
theorem stale_text : believes (startAt two.L [7]) (callerWorld raws sharedB [7]) 1 7 = ((true, false), 1, 2) ∧
    fault twoB two.L [7] (callerWorld raws sharedB [7]) = some (.missing [0, 1, 7] bitTy) := by
  decide +kernel

/-- **No setting exists for a stale world**, by step REP108's refutation. So the premise can't be weakened to any
world. -/
theorem no_stale : ¬ Setting (callerWorld raws twoB .root) bit (callerAt two_called [7, 4]) (ways twoS) :=
  Cleap.REP108.no_setting (n := 1) (budget := 7) (v := true) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Fuel and budget -/

/-- **Fuel zero.** `mix` matches on an unknown, so its search is cut at once. The client of step REP69 still says
`exact`, for 0 and 0. The judgement says `explored`, and not `justified`. `two` never matches on an unknown, and is
justified. -/
theorem fuel_zero : judged mix_called (o := mixS) rfl rfl [2] 0 31 = (.explored, 0, 0) ∧
    believes (startAt mix.L [2]) (callerWorld raws mixB [2]) 0 31 = ((true, true), 0, 0) ∧
    judged two_called (o := twoS) rfl rfl [2] 0 7 = (.justified, 1, 3) := by decide +kernel

/-- **Fuel for the caller alone doesn't help**: with none for the definition the search of `askPair` is cut in the
call. So the condition is one of both. The generator gives the definitions the caller's fuel. -/
theorem fuel_inside :
    believes (fun _ _ => outer raws 1 0 askPair [2]) (callerWorld raws askPair [2]) 1 9 = ((true, true), 0, 0) ∧
    believes (fun _ _ => outer raws 1 1 askPair [2]) (callerWorld raws askPair [2]) 1 9 = ((true, false), 1, 3) := by
  decide +kernel

/-- A budget that is too small gives bounds, at every place the same. -/
theorem small_budget : judged mix_called (o := mixS) rfl rfl .root 1 5 = judged mix_called (o := mixS) rfl rfl [2] 1 5 ∧
    (judged mix_called (o := mixS) rfl rfl [2] 1 5).1 = .bounds := by decide +kernel

/-- **The reader's check is needed**: the result of `pass` isn't read. There is no setting, although the world is
right. -/
theorem unread : reads passS = false ∧
    ¬ Setting (callerWorld raws passB [2]) bit (callerAt pass_called [2]) (ways passS) :=
  ⟨by decide, Cleap.REP108.no_setting (n := 1) (budget := 9) (v := true) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP116.trans_mv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP116.trans_mv
/-- info: 'Cleap.REP116.square' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP116.square
/-- info: 'Cleap.REP116.count_mv_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP116.count_mv_text
/-- info: 'Cleap.REP116.count_place' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP116.count_place
/-- info: 'Cleap.REP116.follows_setting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP116.follows_setting
/-- info: 'Cleap.REP116.called_setting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP116.called_setting
/-- info: 'Cleap.REP116.caller_fueled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP116.caller_fueled
/-- info: 'Cleap.REP116.caller_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP116.caller_enough
/-- info: 'Cleap.REP116.countCaller_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP116.countCaller_exact
/-- info: 'Cleap.Tests.REP116Client.mix_judged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mix_judged
/-- info: 'Cleap.Tests.REP116Client.no_stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_stale
/-- info: 'Cleap.Tests.REP116Client.fuel_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fuel_zero

end Cleap.Tests.REP116Client
