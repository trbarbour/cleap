import Cleap.Bridge.REP15Name
import Cleap.Tests.TraceCount

/-!
# Cleap.Tests.REP15Cond: generated conditionals against the terms of a source (step REP15)

doc/TASK-LEAN-PARALLEL-478.md, REP15; `Cleap/Bridge/REP15Cond.lean`. A `match` on a bit, as `@[logic]` lifts it, against
a term with `.ite`. Each query has its own claim, and each claim is for every level. The terms and their labels are
written by hand. Four outcomes are kept apart: proved; true, but not equal by computation; refuted; and not lifted.
-/

namespace Cleap.Tests.REP15Cond

open Cleap.Trace Cleap.Trace.Cond Cleap.Trace.Demand Cleap.Tests.TraceCount
open KicsLean (DecisionMap Flags ID Normalize Supply searchAt)

/-- The equations of a generated conditional hold by computation at zero and at a successor. -/
local macro "arms_by_level" : term => `(fun
  | 0, _, _ => ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | _ + 1, _, _ => ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩)

/-- What a round shows: each answer's value with its decisions, oldest first; the flags; the nodes. -/
def shown {a : Ty} (r : KicsLean.Result (Own.L a)) : List (Option (Val a) × List (ID × Bool)) × Flags × Nat :=
  (r.answers.map fun x => ((Own.outputs a).read x.value, (x.map.map fun d => (d.1, altsOf [d] == [true])).reverse),
    r.flags, r.nodes)

/-- Two of these are compared by the kernel. -/
theorem same_shown {a : Ty} {x y : List (Option (Val a) × List (ID × Bool)) × Flags × Nat}
    (h : decide (x = y) = true) : x = y := of_decide_eq_true h

/-- The flags of a round that was cut by its budget. -/
def cutShort : Flags := { Flags.none with budgetCut := true }

/-! ## One conditional with unequal branches -/

/-- The branch for `false` has a choice, and the other one has none. -/
@[logic] def lazyQ : Bool := match (false <|> true) with | false => (false <|> true) | true => true
def lazyT : Tm [] Bit := .ite (coin 1) (coin 2) (.lit true)

theorem lazyQ_is : Conditional (a := Bit) lazyQ.L lazyQ.M1.L lazyT := ⟨arms_by_level, fun _ => rfl⟩

/-- **The comparison, at every level.** -/
theorem lazyQ_follows (n : Nat) : Follows (Own.outputs Bit) (lazyQ.L n Supply.root) lazyT n := lazyQ_is.follows n

/-! ### The generated function, form by form -/

section Forms

variable (n : Nat) (x y : Unit → _root_.Bool.L) (D : DecisionMap)

/-- **Failure, a cut, a choice and a guard in the condition**: neither branch is asked before the condition has its
bit. For the function that the generator wrote, at every level and for any two arms. -/
theorem fail_case : Normalize.probe D (lazyQ.M1.L n x y .fail) = .fail :=
  (lazyQ_is.arms n x y).obs_eq follow_bit D .fail fun h => nomatch h
theorem cut_case : Normalize.probe D (lazyQ.M1.L n x y .cut) = .cut :=
  (lazyQ_is.arms n x y).obs_eq follow_bit D .cut fun h => nomatch h
theorem choice_case (i : ID) (ars : List Nat) (alts : Nat → _root_.Bool.L) :
    Normalize.probe D (lazyQ.M1.L n x y (.choice i ars alts)) =
      askChoice D i ars fun k => Normalize.probe D (lazyQ.M1.L n x y (alts k)) := by
  rw [(lazyQ_is.arms n x y).choice]; exact follow_bit.choice D i ars _
theorem guard_case (g : ID) (c : KicsLean.Constraint) (b : _root_.Bool.L) :
    Normalize.probe D (lazyQ.M1.L n x y (.guard g c b)) =
      askGuard D c (Normalize.probe D (lazyQ.M1.L n x y b)) := by
  rw [(lazyQ_is.arms n x y).guard]; exact follow_bit.guard D g c _

/-- **The other branch is not demanded**: where the condition is `false`, the arm for `true` may be anything, and the
other way round. -/
theorem unselected {c : _root_.Bool.L} (y' : Unit → _root_.Bool.L) (h : askBit D c = .value (some false)) :
    Normalize.probe D (lazyQ.M1.L n x y c) = Normalize.probe D (lazyQ.M1.L n x y' c) := by
  rw [(lazyQ_is.arms n x y).obs_eq follow_bit D c (h ▸ fun e => nomatch e),
    (lazyQ_is.arms n x y').obs_eq follow_bit D c (h ▸ fun e => nomatch e), h]
  rfl
theorem unselected' {c : _root_.Bool.L} (x' : Unit → _root_.Bool.L) (h : askBit D c = .value (some true)) :
    Normalize.probe D (lazyQ.M1.L n x y c) = Normalize.probe D (lazyQ.M1.L n x' y c) := by
  rw [(lazyQ_is.arms n x y).obs_eq follow_bit D c (h ▸ fun e => nomatch e),
    (lazyQ_is.arms n x' y).obs_eq follow_bit D c (h ▸ fun e => nomatch e), h]
  rfl

end Forms

/-- An unknown condition, decided to be `true`. -/
def decided : DecisionMap := [(.prog [0], KicsLean.Decision.ctor 1 0)]

/-- **Why unknowns are left out**: there the level counts. At level zero the function cuts, and from level one on it
goes on with the arm. No equation of `Arms` speaks of this form. -/
theorem unknown_zero : Normalize.probe decided
    (lazyQ.M1.L 0 (fun _ => .false) (fun _ => .true) (.hole (.prog [0]))) = .cut :=
  (follow_bit.choice decided (.prog [0]) [0, 0] _).trans rfl
theorem unknown_succ (n : Nat) : Normalize.probe decided
    (lazyQ.M1.L (n + 1) (fun _ => .false) (fun _ => .true) (.hole (.prog [0]))) = .value .true :=
  (follow_bit.choice decided (.prog [0]) [0, 0] _).trans (by cases n <;> rfl)

/-! ### Demands, supply and counts -/

/-- The source's traces: the second place is asked only where the condition is `false`. -/
theorem lazy_traces : traces lazyT 2 = some [([false, false], false), ([false, true], true), ([true], true)] ∧
    (events lazyT [false, true]).map Event.site = [1, 2] ∧ (events lazyT [true]).map Event.site = [1] :=
  ⟨rfl, rfl, rfl⟩

/-- **A sufficient budget, at every level**: five nodes. The answer with the condition `true` has one decision. -/
theorem lazy_round (n : Nat) : shown (a := Bit) (searchAt lazyQ.L n 5) =
    ([(some true, [(.prog [0], true)]), (some false, [(.prog [0], false), (.prog [1], false)]),
      (some true, [(.prog [0], false), (.prog [1], true)])], Flags.none, 5) := by
  rw [lazyQ_is.round_level]; exact same_shown (by decide +kernel)

/-- **A truncated one**: three nodes give one answer of the three, and the flag says that the round was cut. -/
theorem lazy_cut (n : Nat) : shown (a := Bit) (searchAt lazyQ.L n 3) =
    ([(some true, [(.prog [0], true)])], cutShort, 3) := by
  rw [lazyQ_is.round_level]; exact same_shown (by decide +kernel)

/-- **Counts, at every level**: `true` twice and `false` once, as the source has traces. -/
theorem lazy_counts (n : Nat) :
    (valuesOf .bit (searchAt lazyQ.L n 5).answers).count true = 2 ∧
    (valuesOf .bit (searchAt lazyQ.L n 5).answers).count false = 1 :=
  have hb : (searchAt lazyQ.L n 5).flags.budgetCut = false :=
    congrArg (fun x => x.2.1.budgetCut) (lazy_round n)
  ⟨count_generated (d := 2) (lazyQ_follows n) hb rfl, count_generated (d := 2) (lazyQ_follows n) hb rfl⟩

/-- Both branches have a choice. The numbers are given to the condition, to the branch for `false` and to the branch
for `true`, in this order, whichever is asked. -/
@[logic] def bothQ : Bool := match (false <|> true) with | false => (false <|> true) | true => (true <|> false)
def bothT : Tm [] Bit := .ite (coin 1) (coin 2) (.choice 3 (.lit true) (.lit false))

theorem bothQ_is : Conditional (a := Bit) bothQ.L bothQ.M1.L bothT := ⟨arms_by_level, fun _ => rfl⟩

/-- **The supply of the selected branch**: identity `[1]` after `false`, and `[2]` after `true`. -/
theorem both_round (n : Nat) : shown (a := Bit) (searchAt bothQ.L n 7) =
    ([(some false, [(.prog [0], false), (.prog [1], false)]), (some true, [(.prog [0], false), (.prog [1], true)]),
      (some true, [(.prog [0], true), (.prog [2], false)]), (some false, [(.prog [0], true), (.prog [2], true)])],
      Flags.none, 7) := by
  rw [bothQ_is.round_level]; exact same_shown (by decide +kernel)
example : [placeOf bothT (.prog [0]), placeOf bothT (.prog [1]), placeOf bothT (.prog [2])] =
    [some 1, some 2, some 3] := rfl

/-! ## A choice that only one branch uses -/

@[logic] def unusedQ : Bool := let u := (false <|> true); match (false <|> true) with | false => false | true => u
def unusedT : Tm [] Bit := .letS (coin 1) (.ite (coin 2) (.lit false) (.var .here))

theorem unusedQ_is : Conditional (a := Bit) unusedQ.L unusedQ.M1.L unusedT := ⟨arms_by_level, fun _ => rfl⟩

/-- The shared choice is asked after the condition, and only where the branch uses it. -/
theorem unused_traces : traces unusedT 2 = some [([false], false), ([true, false], false), ([true, true], true)] ∧
    (events unusedT [false]).map Event.site = [2] ∧ (events unusedT [true, false]).map Event.site = [2, 1] :=
  ⟨rfl, rfl, rfl⟩
theorem unused_round (n : Nat) : shown (a := Bit) (searchAt unusedQ.L n 5) =
    ([(some false, [(.prog [1], false)]), (some false, [(.prog [1], true), (.prog [0], false)]),
      (some true, [(.prog [1], true), (.prog [0], true)])], Flags.none, 5) := by
  rw [unusedQ_is.round_level]; exact same_shown (by decide +kernel)
theorem unused_cut (n : Nat) : shown (a := Bit) (searchAt unusedQ.L n 2) =
    ([(some false, [(.prog [1], false)])], cutShort, 2) := by
  rw [unusedQ_is.round_level]; exact same_shown (by decide +kernel)

/-! ## A shared condition, read again in the branches

The lift has the literal of the branch for the name `x`, and the reference reads the shared value again. -/

@[logic] def againQ : Bool × Bool :=
  let x := (false <|> true)
  match x with | false => (x, false <|> true) | true => (x, true)
def againT : Tm [] Bits :=
  .letS (coin 1) (.ite (.var .here) (.pair (.var .here) (coin 2)) (.pair (.var .here) (.lit true)))

/-- What the generator wrote. -/
example (n : Nat) (s : Supply) : againQ.L n s = againQ.M1.L n
    (fun _ => .mk .false (Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => .false) fun _ => .true))
    (fun _ => .mk .true .true) (Cleap.choice2 (Cleap.Supply.idAt 0 s) (fun _ => .false) fun _ => .true) := rfl

theorem againQ_is : Conditional (a := Bits) againQ.L againQ.M1.L againT := ⟨arms_by_level, fun _ => rfl⟩

/-- **The two aren't of one shape**, at any level: under the alternative `false` one has a literal, where the other has
the choice again. So `follows_of_alike` (step REP2) can't prove this comparison. -/
theorem again_not_alike (n : Nat) : ¬ Alike Bits (againQ.L n Supply.root) (target againT n) := fun h => by
  cases n <;>
  · cases h with
    | choice i ars h => cases h 0 with
      | mk hx _ => exact nomatch hx

/-- The condition has one decision, though it is read twice. -/
theorem again_round (n : Nat) : shown (a := Bits) (searchAt againQ.L n 5) =
    ([(some (true, true), [(.prog [0], true)]), (some (false, false), [(.prog [0], false), (.prog [1], false)]),
      (some (false, true), [(.prog [0], false), (.prog [1], true)])], Flags.none, 5) := by
  rw [againQ_is.round_level]; exact same_shown (by decide +kernel)
example : traces againT 2 = some [([false, false], (false, false)), ([false, true], (false, true)),
    ([true], (true, true))] := rfl

/-- **Through a second name**: only the name that the `match` has is replaced, and the other one is read again. -/
@[logic] def aliasQ : Bool × Bool :=
  let x := (false <|> true); let y := x
  match y with | false => (x, y) | true => (y, x)
def aliasT : Tm [] Bits := .letS (coin 1) (.letS (.var .here) (.ite (.var .here)
  (.pair (.var (.there .here)) (.var .here)) (.pair (.var .here) (.var (.there .here)))))

theorem aliasQ_is : Conditional (a := Bits) aliasQ.L aliasQ.M1.L aliasT := ⟨arms_by_level, fun _ => rfl⟩
theorem alias_round (n : Nat) : shown (a := Bits) (searchAt aliasQ.L n 3) =
    ([(some (false, false), [(.prog [0], false)]), (some (true, true), [(.prog [0], true)])], Flags.none, 3) := by
  rw [aliasQ_is.round_level]; exact same_shown (by decide +kernel)

/-- **The control: the condition computed again** in the branch, as named code. -/
@[logic] def freshQ : Bool × Bool := match pick with | false => (pick, false <|> true) | true => (pick, true)
def freshT : Tm [] Bits :=
  .letN (coin 1) (.ite (.call .here) (.pair (.call .here) (coin 2)) (.pair (.call .here) (.lit true)))

theorem freshQ_is : Conditional (a := Bits) freshQ.L freshQ.M1.L freshT := ⟨arms_by_level, fun _ => rfl⟩

/-- Six answers against three, and `(true, false)` is a new value. -/
theorem fresh_traces : (traces freshT 3).map List.length = some 6 ∧ howMany freshT 3 (true, false) = some 1 ∧
    howMany againT 2 (true, false) = some 0 := ⟨rfl, rfl, rfl⟩
theorem fresh_round (n : Nat) : (shown (a := Bits) (searchAt freshQ.L n 11)).1.length = 6 ∧
    (shown (a := Bits) (searchAt freshQ.L n 11)).2 = (Flags.none, 11) := by
  rw [freshQ_is.round_level]; decide +kernel

/-! ## Refuted claims

A refutation is a theorem at every level: a map that the search reaches, at which the two ask for different things. -/

/-- The map after the condition's decision. -/
def after (b : Bool) : DecisionMap := [(.prog [0], KicsLean.Decision.ctor (if b then 1 else 0) 0)]

/-- **Exchanged arms.** It follows its own term, and not `lazyT`. -/
@[logic] def exchangedQ : Bool := match (false <|> true) with | false => true | true => (false <|> true)
def exchangedT : Tm [] Bit := .ite (coin 1) (.lit true) (coin 2)

theorem exchangedQ_is : Conditional (a := Bit) exchangedQ.L exchangedQ.M1.L exchangedT := ⟨arms_by_level, fun _ => rfl⟩

/-- By `Arms.step_iff`: the condition is decided alike, so the branches would have to be in step. -/
theorem exchanged_refuted (n : Nat) : ¬ Follows (Own.outputs Bit) (exchangedQ.L n Supply.root) lazyT n := fun h => by
  have h := (Arms.step_iff (exchangedQ_is.arms n _ _) (arms_ref _ _ n) follow_bit follow_refBit (b := false) rfl
    rfl).mp (h 1 (after false) (by cases n <;> exact .head _))
  have e : KicsLean.Bool.L.probe (after false) (tr kics n (coin 2) .nil Supply.root 1) = .need (.prog [1]) [0, 0] :=
    (follow_refBit.choice (after false) (.prog [1]) [0, 0] _).trans rfl
  exact nomatch (show InStep (SameValue .bit) (.value .true) (.need (.prog [1]) [0, 0]) from e ▸ h)

/-- **What a client sees.** The bags of values are the same, `true` twice and `false` once; the decisions aren't. -/
theorem exchanged_round (n : Nat) : shown (a := Bit) (searchAt exchangedQ.L n 5) =
    ([(some true, [(.prog [0], false)]), (some false, [(.prog [0], true), (.prog [1], false)]),
      (some true, [(.prog [0], true), (.prog [1], true)])], Flags.none, 5) := by
  rw [exchangedQ_is.round_level]; exact same_shown (by decide +kernel)

/-- **Cut after one node, the two rounds are the same**, so such a round is no evidence for a claim. -/
theorem exchanged_cut (n : Nat) :
    shown (a := Bit) (searchAt exchangedQ.L n 1) = shown (a := Bit) (searchAt lazyQ.L n 1) ∧
    shown (a := Bit) (searchAt exchangedQ.L n 2) ≠ shown (a := Bit) (searchAt lazyQ.L n 2) := by
  rw [exchangedQ_is.round_level n 1, exchangedQ_is.round_level n 2, lazyQ_is.round_level n 1, lazyQ_is.round_level n 2]
  exact ⟨same_shown (by decide +kernel), fun h => absurd (congrArg (fun x => x.1.length) h) (by decide +kernel)⟩

/-- **The order in which the arms are written doesn't count**: the generator puts the one for `false` first. -/
@[logic] def writtenQ : Bool := match (false <|> true) with | true => true | false => (false <|> true)
theorem writtenQ_is : Conditional (a := Bit) writtenQ.L writtenQ.M1.L lazyT := ⟨arms_by_level, fun _ => rfl⟩

/-- **`bif` is not this conditional.** It is lifted as a function of three known bits, so it demands the branch that
isn't selected too. -/
@[logic] def strictQ : Bool := bif (false <|> true) then true else (false <|> true)

theorem strict_refuted (n : Nat) : ¬ Follows (Own.outputs Bit) (strictQ.L n Supply.root) lazyT n := fun h => by
  have h := h 1 (after true) (by cases n <;> exact .tail _ (.head _))
  have e : Normalize.probe (after true) (strictQ.L n Supply.root) = .need (.prog [1]) [0, 0] := by
    cases n <;> exact (follow_bit.choice (after true) (.prog [0]) [0, 0] _).trans
      ((follow_bit.choice (after true) (.prog [1]) [0, 0] _).trans rfl)
  have e' : Normalize.probe (after true) (target lazyT n) = .value .true := by
    cases n <;> exact (follow_refBit.choice (after true) (.prog [0]) [0, 0] _).trans rfl
  exact nomatch cast (congr (congrArg (InStep (SameValue .bit)) e) e') h

/-- One more answer, with a decision that the reference doesn't have. Computed, at levels zero and one. -/
theorem strict_round : ∀ n, n < 2 → shown (a := Bit) (searchAt strictQ.L n 7) =
    ([(some false, [(.prog [0], false), (.prog [1], false)]), (some true, [(.prog [0], false), (.prog [1], true)]),
      (some true, [(.prog [0], true), (.prog [1], false)]), (some true, [(.prog [0], true), (.prog [1], true)])],
      Flags.none, 7)
  | 0, _ => same_shown (by decide +kernel)
  | 1, _ => same_shown (by decide +kernel)

/-- **The condition computed again** isn't the shared one. -/
theorem fresh_refuted (n : Nat) : ¬ Follows (Own.outputs Bits) (freshQ.L n Supply.root) againT n := fun h => by
  have h := h 0 [] (.head _)
  cases n <;> exact nomatch h

/-! ## True, and not proved by the equation -/

/-- `match coin with | false => false | true => true`. -/
@[logic] def sameQ : Bool := match (false <|> true) with | false => false | true => true

theorem sameQ_is : Conditional (a := Bit) sameQ.L sameQ.M1.L (.ite (coin 1) (.lit false) (.lit true)) :=
  ⟨arms_by_level, fun _ => rfl⟩

/-- `if c then true else false` asks what `c` asks, for every closed `c`: both are `askBitRef`, and then a literal. -/
theorem ite_literals (c : Tm [] Bit) (n : Nat) (D : DecisionMap) :
    Normalize.probe D (target (.ite c (.lit false) (.lit true)) n) = Normalize.probe D (target c n) :=
  have hc := known_target c n D
  ((arms_ref (a := .bit) _ _ n).obs_eq follow_refBit D _ hc).trans
    ((ArmsRef.obs_eq (m := fun t => t) (e₀ := .false) (e₁ := .true)
      ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩ follow_refBit D _ hc).trans
        (congrArg _ (congrArg _ (funext fun | false | true => rfl)))).symm

/-- **So the query follows the bare choice too**, though the two aren't equal by computation (`notByComputation`
below): a failed equation refutes nothing. -/
theorem same_follows (n : Nat) : Follows (Own.outputs Bit) (sameQ.L n Supply.root) (coin 1) n := fun d D hD =>
  ite_literals (coin 1) n D ▸ sameQ_is.follows n d D hD

/-! ## Not lifted as a conditional -/

/-- error: logic: `ite` is called rigidly (tier 2), but it has an explicit type argument -/
#guard_msgs in
@[logic] def ifQ : Bool := if (false <|> true) then true else (false <|> true)

/-! ## The name of the function -/

open Lean Meta Elab
open Cleap.Bridge.REP15Name (condUse checkConditional)

/-- A query by its lift: the generator keeps no constant for the query itself. -/
def query (lift : Name) : Name := lift.getPrefix

/-- The answer of a check, as one line. -/
def said {α : Type} (show_ : α → MessageData) : Except String α → MessageData
  | .ok x => m!"accepted: {show_ x}"
  | .error e => m!"refused: {e}"

/-- info: accepted: Cleap.Tests.REP15Cond.lazyQ.M1.L -/
#guard_msgs in run_meta logInfo (said (m!"{·}") (condUse (← getEnv) (query ``lazyQ.L)))
/-- info: refused: `Cleap.Tests.REP15Cond.strictQ.L` has no `match` -/
#guard_msgs in run_meta logInfo (said (m!"{·}") (condUse (← getEnv) (query ``strictQ.L)))
/-- info: refused: `Cleap.Tests.TraceCount.gSnd.M1.L` has 3 arguments, and a conditional has 4 -/
#guard_msgs in run_meta logInfo (said (m!"{·}") (condUse (← getEnv) (query ``gSnd.L)))

/-- Two conditionals in one query, one inside the other. -/
@[logic] def nestedQ : Bool :=
  let x := (false <|> true)
  match x with | false => (match x with | false => (false <|> true) | true => true) | true => false
def nestedT : Tm [] Bit :=
  .letS (coin 1) (.ite (.var .here) (.ite (.var .here) (coin 2) (.lit true)) (.lit false))

/-- info: refused: `Cleap.Tests.REP15Cond.nestedQ.L` uses 2 `match` functions; one is taken -/
#guard_msgs in run_meta logInfo (said (m!"{·}") (condUse (← getEnv) (query ``nestedQ.L)))

-- Every claim of this module names the function that stands in its lift.
#guard_msgs in run_meta
  for (q, thm) in [((query ``lazyQ.L), ``lazyQ_is), ((query ``bothQ.L), ``bothQ_is), ((query ``unusedQ.L), ``unusedQ_is), ((query ``againQ.L), ``againQ_is),
      ((query ``aliasQ.L), ``aliasQ_is), ((query ``freshQ.L), ``freshQ_is), ((query ``exchangedQ.L), ``exchangedQ_is), ((query ``writtenQ.L), ``writtenQ_is),
      ((query ``sameQ.L), ``sameQ_is)] do
    if let .error e := checkConditional (← getEnv) q thm then throwError e

/-- **The claim `Conditional q.L m e` as a command would add it**, with the equation left to the kernel; then the check
by name. `arms` is the theorem of the six equations for `m`. Nothing stays in the environment. -/
def claimed (q m arms e : Name) : MetaM MessageData := withoutModifyingEnv do
  let a := mkConst ``Bit
  let own := mkApp (mkConst ``Own.L) a
  let lift := mkConst (q ++ `L)
  let type := mkAppN (mkConst ``Conditional) #[a, lift, mkConst m, mkConst e]
  let eq := .lam `n (mkConst ``Nat) (mkApp2 (mkConst ``Eq.refl [1]) own
    (mkApp2 lift (.bvar 0) (mkConst ``Supply.root))) .default
  let value := mkAppN (mkConst ``Conditional.mk) #[a, lift, mkConst m, mkConst e, mkConst arms, eq]
  match (← getEnv).addDeclCore 0 0 (.thmDecl { name := `claim, levelParams := [], type, value }) none with
  | .error (.declTypeMismatch ..) | .error (.appTypeMismatch ..) => return "the kernel refuses the equation"
  | .error e => throwError "{e.toMessageData {}}"
  | .ok env => return m!"the kernel accepts it; by name {said (fun _ => "the same") (checkConditional env q `claim)}"

theorem lazy_arms : ∀ n x y, Arms (x ()) (y ()) (lazyQ.M1.L n x y) := lazyQ_is.arms
theorem both_arms : ∀ n x y, Arms (x ()) (y ()) (bothQ.M1.L n x y) := bothQ_is.arms
theorem nested_arms : ∀ n x y, Arms (x ()) (y ()) (nestedQ.M1.L n x y) := arms_by_level
def bareT : Tm [] Bit := coin 1
theorem same_arms : ∀ n x y, Arms (x ()) (y ()) (sameQ.M1.L n x y) := sameQ_is.arms

/-- info: the kernel accepts it; by name accepted: the same -/
#guard_msgs in run_meta logInfo (← claimed (query ``lazyQ.L) ``lazyQ.M1.L ``lazy_arms ``lazyT)
/-- info: the kernel accepts it; by name refused: `claim` doesn't name `Cleap.Tests.REP15Cond.lazyQ.M1.L`, the function that stands in `Cleap.Tests.REP15Cond.lazyQ.L` -/
#guard_msgs in run_meta logInfo (← claimed (query ``lazyQ.L) ``bothQ.M1.L ``both_arms ``lazyT)
/-- info: the kernel accepts it; by name refused: `Cleap.Tests.REP15Cond.nestedQ.L` uses 2 `match` functions; one is taken -/
#guard_msgs in run_meta logInfo (← claimed (query ``nestedQ.L) ``nestedQ.M1.L ``nested_arms ``nestedT)
-- `notByComputation`: a true claim, `same_follows`, that the equation doesn't prove; and a false one.
/-- info: the kernel refuses the equation -/
#guard_msgs in run_meta logInfo (← claimed (query ``sameQ.L) ``sameQ.M1.L ``same_arms ``bareT)
/-- info: the kernel refuses the equation -/
#guard_msgs in run_meta logInfo (← claimed (query ``lazyQ.L) ``lazyQ.M1.L ``lazy_arms ``exchangedT)

/-- **A function under another name.** The equation holds, and the comparison it gives is true; the claim names a
function that doesn't stand in the lift. -/
def otherName : Matcher Bit := lazyQ.M1.L
theorem renamed : Conditional (a := Bit) lazyQ.L otherName lazyT := ⟨arms_by_level, fun _ => rfl⟩
/-- info: refused: `Cleap.Tests.REP15Cond.renamed` doesn't name `Cleap.Tests.REP15Cond.lazyQ.M1.L`, the function that stands in `Cleap.Tests.REP15Cond.lazyQ.L` -/
#guard_msgs in run_meta logInfo (said (fun _ => "the same") (checkConditional (← getEnv) (query ``lazyQ.L) ``renamed))

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP15Cond.lazyQ_follows' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms lazyQ_follows
/-- info: 'Cleap.Tests.REP15Cond.lazy_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lazy_counts
/-- info: 'Cleap.Tests.REP15Cond.exchanged_refuted' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms exchanged_refuted
/-- info: 'Cleap.Tests.REP15Cond.same_follows' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms same_follows

end Cleap.Tests.REP15Cond
