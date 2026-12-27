import Cleap.Bridge.REP76Agree
import Cleap.Bridge.REP106Calls
import Cleap.Tests.REP106Queries

/-!
# Cleap.Tests.REP106Client: counts for queries that call others (step REP106)

doc/TASK-LEAN-AFTER-1017.md (#1033), "REP106"; `Cleap/Bridge/REP106Calls.lean`; doc/reports/REPORT-REP106.md. The
queries are in `Cleap/Tests/REP106Queries.lean`, and this module imports them.

1. Seven generated callers are callers in the sense of `Called`. The definitions they call follow their own texts, three of
   them by `agreement%` of step REP76. The longer texts are those that `source%` reads.
2. The names: which places the draws have, and that a caller isn't its longer text with the names left alone.
3. The counts, at every place, positive fuel and budget from a bound on. No run is computed.
4. What is refused, and where: a result that is not read, by `reads`; the world without the transport, at the count; one
   call for two; no fuel for the definition.
-/

namespace Cleap.Tests.REP106Client

open Cleap.REP24 Cleap.REP31 Cleap.REP35 Cleap.REP56 Cleap.REP67 Cleap.REP76 Cleap.REP106
open Cleap.Tests.REP106Queries
open KicsLean (Program Supply)

/-! ## The definitions -/

/-- The texts of `bit`, `pair`, `yes`, `never` and `unknown`. -/
def raws : Fin 5 → Raw 0
  | 0 => .or (.lit false) (.lit true)
  | 1 => .bind .free (.bind (.or (.lit false) (.lit true)) (.test (.var 1) (.var 0) (.lit false)))
  | 2 => .lit true
  | 3 => .post (.lit false) (.lit true)
  | 4 => .free

theorem bit_follows : Follows bit.L (ofTm (source% bit)) := agreement% bit
theorem pair_follows : Follows pair.L (ofTm (source% pair)) := agreement% pair
theorem unknown_follows : Follows unknown.L (ofTm (source% unknown)) := agreement% unknown

theorem bit_call (n k : Nat) (s : Supply) : (bit.L n (Cleap.Supply.site k s)).toRef = (called raws n s 0 k).1 :=
  call_ref bit_follows rfl n k s
theorem pair_call (n k : Nat) (s : Supply) : (pair.L n (Cleap.Supply.site k s)).toRef = (called raws n s 1 k).1 :=
  call_ref pair_follows rfl n k s
theorem yes_call (n k : Nat) (s : Supply) : (yes.L n).toRef = (called raws n s 2 k).1 := rfl
theorem never_call (n k : Nat) (s : Supply) : (never.L n).toRef = (called raws n s 3 k).1 := ensure_ref _ n _
theorem unknown_call (n k : Nat) (s : Supply) :
    (unknown.L n (Cleap.Supply.site k s)).toRef = (called raws n s 4 k).1 :=
  call_ref unknown_follows rfl n k s

/-! ## The callers -/

/-- `match x with | true => true | false => false`. -/
def ask {m Γ : Nat} (x : Fin Γ) : Body m Γ := .test (.var x) (.lit true) (.lit false)

def oneB : Body 5 0 := .bind (.call 0) (.test (.var 0) (.lit false) (.lit true))
def twoB : Body 5 0 := .bind (.call 0) (.bind (.call 0) (.test (.var 1) (ask 0) (.lit false)))
/-- Below the match on `x` the generator has put its value for `x`. -/
def sharedB : Body 5 0 :=
  .bind (.call 0) (.test (.var 0) (.test (.lit true) (.lit true) (.lit false)) (.lit false))
def mixB : Body 5 0 := .bind .free (.bind (.call 1) (.bind .free (.test (.var 2) (ask 1) (ask 0))))
def afterB : Body 5 0 := .bind (.call 2) (.bind .free (.test (.var 1) (ask 0) (.lit false)))
def neverB : Body 5 0 := .bind (.call 3) (.bind .free (.test (.var 0) (ask 1) (.lit false)))
def passB : Body 5 0 := .bind (.call 4) (.var 0)

abbrev oneS := ofTm (source% one)
abbrev twoS := ofTm (source% two)
abbrev sharedS := ofTm (source% shared)
abbrev mixS := ofTm (source% mix)
abbrev afterS := ofTm (source% after)
abbrev neverS := ofTm (source% afterNever)
abbrev passS := ofTm (source% pass)

/-- **`source%` writes the calls out**: its text, after the generator's substitution, is the
caller's with the texts put in. -/
theorem texts : oneS.map Raw.given = some (oneB.inline raws) ∧ twoS.map Raw.given = some (twoB.inline raws) ∧
    sharedS.map Raw.given = some (sharedB.inline raws) ∧ mixS.map Raw.given = some (mixB.inline raws) ∧
    afterS.map Raw.given = some (afterB.inline raws) ∧ neverS.map Raw.given = some (neverB.inline raws) ∧
    passS.map Raw.given = some (passB.inline raws) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem one_called : Called one.L raws oneB := fun n s => by
  refine ((isTest one.M1.G : IsTest one.M1.L) n _ _ _).trans ?_
  rw [bit_call]; rfl
theorem two_called : Called two.L raws twoB := fun n s => by
  refine ((isTest two.M1.G : IsTest two.M1.L) n _ _ _).trans ?_
  rw [(isTest two.M2.G : IsTest two.M2.L) n _ _ _, bit_call, bit_call]; rfl
theorem shared_called : Called shared.L raws sharedB := fun n s => by
  refine ((isTest shared.M1.G : IsTest shared.M1.L) n _ _ _).trans ?_
  rw [(isTest shared.M2.G : IsTest shared.M2.L) n _ _ _, bit_call]; rfl
theorem mix_called : Called mix.L raws mixB := fun n s => by
  refine ((isTest mix.M1.G : IsTest mix.M1.L) n _ _ _).trans ?_
  rw [(isTest mix.M2.G : IsTest mix.M2.L) n _ _ _, (isTest mix.M3.G : IsTest mix.M3.L) n _ _ _, pair_call]; rfl
theorem after_called : Called after.L raws afterB := fun n s => by
  refine ((isTest after.M1.G : IsTest after.M1.L) n _ _ _).trans ?_
  rw [(isTest after.M2.G : IsTest after.M2.L) n _ _ _, yes_call n 0 s]; rfl
theorem never_called : Called afterNever.L raws neverB := fun n s => by
  refine ((isTest afterNever.M1.G : IsTest afterNever.M1.L) n _ _ _).trans ?_
  rw [(isTest afterNever.M2.G : IsTest afterNever.M2.L) n _ _ _, never_call n 0 s]; rfl
theorem pass_called : Called pass.L raws passB := fun n s => unknown_call n 0 s

/-! ## The names -/

/-- The places of the draws, in the order of the longer text. **Two calls have two places, one shared result has one.**
A call without a draw takes no number. -/
theorem places : (oneB.paths (sizes raws) 0).1 = [[0, 0]] ∧ (twoB.paths (sizes raws) 0).1 = [[0, 0], [0, 1]] ∧
    (sharedB.paths (sizes raws) 0).1 = [[0, 0]] ∧ (mixB.paths (sizes raws) 0).1 = [[0], [0, 1], [1, 1], [2]] ∧
    (afterB.paths (sizes raws) 0).1 = [[0]] ∧ (neverB.paths (sizes raws) 0).1 = [[0]] := by decide

def label : KicsLean.Bool.L → Option KicsLean.ID
  | .choice i _ _ | .hole i => some i
  | _ => none
/-- Below the first choice, on the side of `true`. -/
def onTrue : KicsLean.Bool.L → KicsLean.Bool.L
  | .choice _ _ alts => alts 1
  | t => t

/-- **No name is preserved by itself.** With one draw in the definition the first name is already another, for one call,
for two and for a shared result. In `mix` the caller's own first name is the same, and the next one isn't. -/
theorem names_differ : ¬ Follows one.L oneS ∧ ¬ Follows two.L twoS ∧ ¬ Follows shared.L sharedS ∧
    ¬ Follows mix.L mixS := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨r, hr, h⟩; cases hr
    have c := congrArg label (h 1 .root); revert c; decide +kernel
  · intro ⟨r, hr, h⟩; cases hr
    have c := congrArg label (h 1 .root); revert c; decide +kernel
  · intro ⟨r, hr, h⟩; cases hr
    have c := congrArg label (h 1 .root); revert c; decide +kernel
  · intro ⟨r, hr, h⟩; cases hr
    have c := congrArg (fun t => label (onTrue t)) (h 1 .root); revert c; decide +kernel

/-- **Where the definition has no draw the names are kept**, so step REP76's statement holds as it is. -/
theorem names_kept : Follows after.L afterS ∧ Follows afterNever.L neverS :=
  ⟨⟨_, rfl, fun n s => ((after_called n s).trans (kept (by decide) n s))⟩,
   ⟨_, rfl, fun n s => ((never_called n s).trans (kept (by decide) n s))⟩⟩

/-! ## The counts, without a run -/

/-- What the client sees, in the world with the caller's names. -/
abbrev counted (p : Body 5 0) (q : Program _root_.Bool.L) (s : Supply) (n budget : Nat) (v : Bool) : Nat :=
  total _root_.Bool.L.refIso (REP106.world raws p s) (started q s) n budget v

theorem one_count (s : Supply) (n : Nat) {budget : Nat} (hb : 3 ≤ budget) (v : Bool) :
    counted oneB one.L s (n + 1) budget v = 1 :=
  (one_called.count (o := oneS) rfl (by decide) s n hb v).trans (by revert v; decide)
/-- **Two calls are two draws.** -/
theorem two_count (s : Supply) (n : Nat) {budget : Nat} (hb : 7 ≤ budget) (v : Bool) :
    counted twoB two.L s (n + 1) budget v = if v then 1 else 3 :=
  (two_called.count (o := twoS) rfl (by decide) s n hb v).trans (by revert v; decide)
/-- **A shared result is one draw.** -/
theorem shared_count (s : Supply) (n : Nat) {budget : Nat} (hb : 3 ≤ budget) (v : Bool) :
    counted sharedB shared.L s (n + 1) budget v = 1 :=
  (shared_called.count (o := sharedS) rfl (by decide) s n hb v).trans (by revert v; decide)
theorem mix_count (s : Supply) (n : Nat) {budget : Nat} (hb : 31 ≤ budget) (v : Bool) :
    counted mixB mix.L s (n + 1) budget v = if v then 6 else 10 :=
  (mix_called.count (o := mixS) rfl (by decide) s n hb v).trans (by revert v; decide)

/-- **A check from outside**: the runs at one place give these numbers. Nothing above uses this. -/
theorem runs : (∀ v, counted oneB one.L .root 1 3 v = 1) ∧ (∀ v, counted twoB two.L .root 1 7 v = if v then 1 else 3) ∧
    (∀ v, counted sharedB shared.L .root 1 3 v = 1) ∧ (∀ v, counted mixB mix.L .root 1 31 v = if v then 6 else 10) := by
  decide +kernel

/-! ## What is refused -/

/-- **The reader condition**: the result of `pass` is the unknown of the definition. The texts and the names agree,
`reads` is false, and the count would be wrong: 0 and 2, where the source has 1 and 1. -/
theorem not_read : reads passS = false ∧ (∀ v, ways passS v = 1) ∧
    ∀ v, counted passB pass.L .root 1 9 v = if v then 0 else 2 := by
  decide +kernel

/-- **The world without the transport** has the names of the longer text. -/
abbrev plain (o : Option (Raw 0)) (q : Program _root_.Bool.L) (v : Bool) : Nat :=
  total _root_.Bool.L.refIso (REP76.world o .root) (started q .root) 1 31 v

/-- **The transport is needed**: the longer text's own names give other counts for the same runs, such as 2 for 1
and 12 for 6. -/
theorem other_names : (∀ v, plain oneS one.L v = 2 ∧ ways oneS v = 1) ∧
    (∀ v, plain sharedS shared.L v = 2 ∧ ways sharedS v = 1) ∧
    plain twoS two.L true = 4 ∧ ways twoS true = 1 ∧ plain mixS mix.L true = 12 ∧ ways mixS true = 6 := by
  decide +kernel

example (s : Supply) (v : Bool) : True := by
  fail_if_success
    have : total _root_.Bool.L.refIso (REP76.world oneS s) (started one.L s) 1 3 v = ways oneS v :=
      one_called.count (o := oneS) rfl (by decide) s 0 (by decide) v
  have : counted oneB one.L s 1 3 v = ways oneS v := one_called.count (o := oneS) rfl (by decide) s 0 (by decide) v
  trivial

/-- **The place is part of the names**: for `one` started at the place `[1]`, the world of the root gives 2 for 1. -/
theorem other_place : (∀ v, total _root_.Bool.L.refIso (REP106.world raws oneB .root) (started one.L [1]) 1 3 v = 2) ∧
    ∀ v, counted oneB one.L [1] 1 3 v = 1 := by decide +kernel

/-- `shared` with a call for each use. -/
def splitB : Body 5 0 :=
  .bind (.call 0) (.bind (.call 0) (.test (.var 1) (.test (.var 0) (.lit true) (.lit false)) (.lit false)))

/-- **A shared result isn't two calls**, and two calls aren't one: below the first `true` one of them draws again. -/
theorem sharing : ¬ Called shared.L raws splitB ∧ ¬ Called two.L raws sharedB := by
  constructor <;> intro h <;> have c := congrArg (fun t => (label (onTrue t)).isSome) (h 1 .root) <;>
    revert c <;> decide +kernel

/-! ## Fuel -/

/-- The search is cut where every choice is `true`. -/
def isCut : KicsLean.Bool.L → Bool
  | .choice _ _ alts => isCut (alts 1)
  | .cut => true
  | _ => false

/-- A caller of `pair`, whose match on an unknown needs fuel. -/
def askPair : Body 5 0 := .bind (.call 1) (ask 0)

/-- **One unit is enough for the generated program, and none isn't.** Were a call to take a unit, two would be
enough, and one would cut the search in the definition. -/
theorem fuel : (∀ s n, outer raws (n + 1) (n + 1) askPair s = outer raws 1 1 askPair s) ∧
    (∀ s n, outer raws (n + 2) (n + 1) askPair s = outer raws 1 1 askPair s) ∧
    isCut (outer raws 0 0 askPair .root) = true ∧ isCut (outer raws 1 0 askPair .root) = true ∧
    isCut (outer raws 1 1 askPair .root) = false := by
  have low : ∀ s, outer raws 1 1 askPair s = _ := fun s => called_enough askPair s (c := 0) (n := 1) (Nat.le_refl 1) 0
  refine ⟨fun s n => ?_, fun s n => ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact (called_enough askPair s (c := 0) (n := n + 1) (by omega) 0).trans (low s).symm
  · exact (called_enough askPair s (c := 1) (n := n + 2) (by omega) 0).trans (low s).symm

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP106.called_inline' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP106.called_inline
/-- info: 'Cleap.REP106.called_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP106.called_enough
/-- info: 'Cleap.REP106.Called.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP106.Called.count
/-- info: 'Cleap.Tests.REP106Client.mix_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP106Client.mix_count
/-- info: 'Cleap.Tests.REP106Client.names_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms names_differ
/-- info: 'Cleap.Tests.REP106Client.names_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms names_kept
/-- info: 'Cleap.Tests.REP106Client.fuel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fuel
/-- info: 'Cleap.Tests.REP106Client.runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runs

end Cleap.Tests.REP106Client
