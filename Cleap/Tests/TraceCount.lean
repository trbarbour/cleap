import Cleap
import Cleap.Bridge.TraceValues
import Cleap.Std.Bool
import Cleap.Std.Prod

/-!
# Cleap.Tests.TraceCount: counts from the choices of a source (step C6, tests T1 to T4, T7 to T10, and K6)

doc/TASK-C6.md; `Cleap/Source/Trace.lean`, `Cleap/Bridge/TraceCount.lean`. Every count here comes from
`count_howMany`, which runs the source's evaluator and not the search. That the hypothesis of the
theorem holds, an exhaustive search with ground answers, is checked apart, by `#guard`.

T5 and T6, the row for counts in the owners' contract, are in `Cleap.Tests.CountDerivations` and
`Cleap.Bridge.E6Tests` (step C6.1).
-/

namespace Cleap.Tests.TraceCount

open Cleap.Trace
open KicsLean (groundAnswers Supply)

abbrev Bit : Ty := .bit
abbrev Bits : Ty := .pair .bit .bit

/-- `false <|> true` at the place `i`. -/
def coin {Γ : Ctx} (i : Nat) : Tm Γ Bit := .choice i (.lit false) (.lit true)

/-- `false <|> false` at the place `i`: two ways to the same value. -/
def zz {Γ : Ctx} (i : Nat) : Tm Γ Bit := .choice i (.lit false) (.lit false)

/-- Whether a search of the translation ends with ground answers. -/
def ends {a : Ty} (e : Tm [] a) : Bool := (groundAnswers (refining e) 0 100).isSome

/-! ## T1: the five programs of Q22 -/

def p1 : Tm [] Bit := .lit false
def p2 : Tm [] Bit := zz 1
def p3 : Tm [] Bit := .letS (coin 1) (.lit false)
def p4 : Tm [] Bits := .letS (coin 1) (.pair (.var .here) (.var .here))
def p5 : Tm [] Bits := .pair (coin 1) (coin 2)

section Counts

variable {k budget : Nat}

theorem t1_p1 {vs : List (Val Bit)} (h : groundAnswers (refining p1) k budget = some vs) :
    vs.count false = 1 := count_howMany (d := 0) h rfl

theorem t1_p2 {vs : List (Val Bit)} (h : groundAnswers (refining p2) k budget = some vs) :
    vs.count false = 2 := count_howMany (d := 1) h rfl

/-- **T4**, a choice that nothing demands: one way, and no event. -/
theorem t1_p3 {vs : List (Val Bit)} (h : groundAnswers (refining p3) k budget = some vs) :
    vs.count false = 1 := count_howMany (d := 0) h rfl

theorem t1_p4 {vs : List (Val Bits)} (h : groundAnswers (refining p4) k budget = some vs) :
    vs.count (false, false) = 1 ∧ vs.count (true, true) = 1 ∧ vs.count (false, true) = 0 ∧
      vs.length = 2 :=
  ⟨count_howMany (d := 1) h rfl, count_howMany (d := 1) h rfl, count_howMany (d := 1) h rfl,
    length_traces (d := 1) p4 h rfl⟩

theorem t1_p5 {vs : List (Val Bits)} (h : groundAnswers (refining p5) k budget = some vs) :
    vs.count (false, false) = 1 ∧ vs.count (false, true) = 1 ∧ vs.count (true, false) = 1 ∧
      vs.count (true, true) = 1 ∧ vs.length = 4 :=
  ⟨count_howMany (d := 2) h rfl, count_howMany (d := 2) h rfl, count_howMany (d := 2) h rfl,
    count_howMany (d := 2) h rfl, length_traces (d := 2) p5 h rfl⟩

end Counts

#guard ends p1 && ends p2 && ends p3 && ends p4 && ends p5

/-! ## T3: one run, two reads; two uses, two runs -/

/-- Code that is used twice. -/
def twice : Tm [] Bits := .letN (coin 1) (.pair (.call .here) (.call .here))

example : traces p4 1 = some [([false], (false, false)), ([true], (true, true))] := rfl
example : events p4 [true] = [⟨1, true⟩] := rfl

/-- The same place, two events: the position in the list tells them apart. -/
example : events twice [true, false] = [⟨1, true⟩, ⟨1, false⟩] := rfl
example : (traces twice 2).map List.length = some 4 := rfl

/-! ## T4: a shared choice that is demanded in one branch only -/

/-- `let x := coin; if coin then x else false`. -/
def branch : Tm [] Bit := .letS (coin 1) (.ite (coin 2) (.lit false) (.var .here))

example : traces branch 2 = some [([false], false), ([true, false], false), ([true, true], true)] := rfl
example : events branch [false] = [⟨2, false⟩] := rfl
example : events branch [true, true] = [⟨2, true⟩, ⟨1, true⟩] := rfl

theorem t4 {k budget : Nat} {vs : List (Val Bit)}
    (h : groundAnswers (refining branch) k budget = some vs) :
    vs.count false = 2 ∧ vs.count true = 1 :=
  ⟨count_howMany (d := 2) h rfl, count_howMany (d := 2) h rfl⟩

#guard ends branch

/-! ## T2: two errors that make up for each other

A translation that gives two choices of a pair one identity, and one that gives a shared choice an
identity for each use. They are the right translations of two other programs, `apartM` and `sharedM`,
which is how they are written here. -/

/-- Two independent choices. -/
def apart : Tm [] Bits := .pair (zz 1) (zz 2)
/-- One shared choice. -/
def shared : Tm [] Bits := .letS (zz 3) (.pair (.var .here) (.var .here))
/-- The mutant of `apart`: one identity for the two. -/
def apartM : Tm [] Bits := .letS (zz 1) (.pair (.var .here) (.var .here))
/-- The mutant of `shared`: one identity for each use. -/
def sharedM : Tm [] Bits := .letN (zz 3) (.pair (.call .here) (.call .here))

def whole : Tm [] (.pair Bits Bits) :=
  .pair (.pair (zz 1) (zz 2)) (.letS (zz 3) (.pair (.var .here) (.var .here)))
def wholeM : Tm [] (.pair Bits Bits) :=
  .pair (.letS (zz 1) (.pair (.var .here) (.var .here)))
    (.letN (zz 3) (.pair (.call .here) (.call .here)))

/-- What the correspondence says of a translation `t` of the program `e`: for each value, a list of
`t`'s derivations, as many as there are traces. -/
def SameNumber {a : Ty} (e : Tm [] a) (t : L a) : Prop :=
  ∀ (v : Val a) (l : List (List Bool)), l.Nodup → (∀ ks, ks ∈ l ↔ Valid e v ks) →
    ∃ m, KicsLean.Enumerates (KicsLean.DerivationOf t v) m ∧ m.length = l.length

/-- The translation has it. -/
theorem sameNumber_target {a : Ty} (e : Tm [] a) : SameNumber e (target e 0) := fun v _ hl hm =>
  ⟨_, enumerates_traces e 0 v hl hm, List.length_map _⟩

/-- A translation that is right for `e'` isn't for `e`, if a value has another number of traces. -/
theorem not_sameNumber {a : Ty} {e e' : Tm [] a} {d d' n n' : Nat} {v : Val a}
    (h : howMany e d v = some n) (h' : howMany e' d' v = some n') (hn : n ≠ n') :
    ¬ SameNumber e (target e' 0) := by
  unfold howMany at h h'
  split at h <;> cases h
  split at h' <;> cases h'
  rename_i _ l hl _ l' hl'
  intro hs
  obtain ⟨m, hm, hlen⟩ := hs v _ (tracesOf_nodup hl v) (tracesOf_mem hl v)
  have := hm.length_eq (enumerates_traces e' 0 v (tracesOf_nodup hl' v) (tracesOf_mem hl' v))
  exact hn (hlen.symm.trans (this.trans (List.length_map _)))

/-- **Each error alone is refused**: 4 against 2, and 2 against 4. -/
theorem t2_apart : ¬ SameNumber apart (target apartM 0) :=
  not_sameNumber (d := 2) (d' := 1) (v := (false, false)) (n := 4) (n' := 2) rfl rfl (by decide)
theorem t2_shared : ¬ SameNumber shared (target sharedM 0) :=
  not_sameNumber (d := 1) (d' := 2) (v := (false, false)) (n := 2) (n' := 4) rfl rfl (by decide)

/-- **Together they have the same traces**: eight, with the same alternatives and the same values. -/
theorem t2_together : traces whole 3 = traces wholeM 3 := rfl
example : (traces whole 3).map List.length = some 8 := rfl

/-- So a statement about the values, the numbers and the alternatives of whole programs holds for the
wrong translation too. -/
theorem t2_unseen : SameNumber whole (target wholeM 0) := fun v l hl hm => by
  have hw : traces whole 3 = some _ := rfl
  have hw' : traces wholeM 3 = some _ := rfl
  obtain ⟨m, hm', hlen⟩ := sameNumber_target wholeM v l hl fun ks =>
    (hm ks).trans ((tracesOf_mem hw v ks).symm.trans (tracesOf_mem hw' v ks))
  exact ⟨m, hm', hlen⟩

/-- The places see it: the wrong translation makes decisions at identities where the right one has no
choice. -/
theorem t2_places : (events whole [false, false, false]).map eventView ≠
    ((derivationAt wholeM 0 ((false, false), (false, false)) [false, false, false]).map.map
      (decisionView (placeOf whole))).reverse := by decide

/-- For the right translation this is `events_places`; here the places are 1, 2 and 3. -/
example : (events whole [false, false, false]).map Event.site = [1, 2, 3] := rfl
example : (events wholeM [false, false, false]).map Event.site = [1, 3, 3] := rfl

#guard ends whole && ends wholeM

/-! ## T7: a part that isn't read, and two orders -/

/-- `(coin, coin).1`. -/
def firstOnly : Tm [] Bit := .fst (.pair (coin 1) (coin 2))

/-- The second choice isn't demanded: no trace has an event for it, and the count isn't multiplied. -/
example : traces firstOnly 2 = some [([false], false), ([true], true)] := rfl
example : events firstOnly [true] = [⟨1, true⟩] := rfl

theorem t7 {k budget : Nat} {vs : List (Val Bit)}
    (h : groundAnswers (refining firstOnly) k budget = some vs) :
    vs.count false = 1 ∧ vs.count true = 1 ∧ vs.length = 2 :=
  ⟨count_howMany (d := 2) h rfl, count_howMany (d := 2) h rfl, length_traces (d := 2) firstOnly h rfl⟩

#guard ends firstOnly

/-- Two shared choices, read in the order of their bindings. -/
def forwards : Tm [] Bits :=
  .letS (coin 1) (.letS (coin 2) (.pair (.var (.there .here)) (.var .here)))
/-- The same two, read in the other order. -/
def backwards : Tm [] Bits :=
  .letS (coin 1) (.letS (coin 2) (.pair (.var .here) (.var (.there .here))))

/-- The lists of alternatives and the values agree. -/
example : traces forwards 2 = traces backwards 2 := rfl
/-- The places tell the orders apart, in the source and in the search. -/
example : events forwards [false, true] = [⟨1, false⟩, ⟨2, true⟩] := rfl
example : events backwards [false, true] = [⟨2, false⟩, ⟨1, true⟩] := rfl
example : (derivationAt backwards 0 (false, true) [false, true]).map.map Prod.fst =
    [.prog [0], .prog [1]] := rfl

/-! ## T10: a fault that a replay accepts

The translation of `p5` with the numbers of its two choices exchanged. Read with any list of
alternatives, it gives the value that the source gives, and the map that comes out gives it again. So a
replay by the same translation sees nothing. -/

/-- `(coin, coin)`, the first choice with the second one's identity. -/
def exchanged : Cleap.Trace.L Bits :=
  KicsLean.Pair.L.mk
    (kics.choice2 (.prog [1]) (fun _ => kics.lit false) (fun _ => kics.lit true))
    (kics.choice2 (.prog [0]) (fun _ => kics.lit false) (fun _ => kics.lit true))

/-- The replay is content: the list is used up, the value is right, and the map says the list. -/
theorem t10_replay (j k : Bool) :
    ∃ D, Cleap.Trace.whole Bits exchanged [] [j, k] = .ok (j, k) D [] ∧ altsOf D = [j, k] := by
  cases j <;> cases k <;> exact ⟨_, rfl, rfl⟩

/-- **The relation of the proof refuses it**: no world relates the end of the source's run to the end of
this reading (`Inv` has the events in step with the decisions, at their places). -/
theorem t10_refused (j k : Bool) : ¬ Same (placeOf p5)
    (fun v st v' D ks => v = v' ∧ ∃ W, Inv (placeOf p5) 0 [j, k] Idle W st D ks)
    (run p5 [j, k]) (Cleap.Trace.whole Bits exchanged [] [j, k]) := by
  intro h
  cases j <;> cases k <;> (obtain ⟨_, W, hI⟩ := h; exact absurd hI.log (by decide))

/-- The first event whose decision is at another place or takes another alternative: its position, the
source's place, and the decision's (`none`: an identity that the right translation doesn't have). -/
def mismatch : List (Option Nat × Bool) → List (Option Nat × Bool) → Option (Nat × Option Nat × Option Nat) :=
  go 0
where
  go : Nat → List (Option Nat × Bool) → List (Option Nat × Bool) → Option (Nat × Option Nat × Option Nat)
    | _, [], [] => none
    | n, [], d :: _ => some (n, none, d.1)
    | n, e :: _, [] => some (n, e.1, none)
    | n, e :: es, d :: ds => if e = d then go (n + 1) es ds else some (n, e.1, d.1)

theorem mismatch_self (l : List (Option Nat × Bool)) : mismatch l l = none := go_self l 0
where
  go_self : ∀ (l : List (Option Nat × Bool)) (n : Nat), mismatch.go n l l = none
    | [], _ => rfl
    | _ :: l, n => (ite_eq_left rfl).trans (go_self l (n + 1))

/-- For the right translation nothing is reported, for any program and trace. -/
theorem mismatch_none {a : Ty} {e : Tm [] a} {v : Val a} {ks : List Bool} (h : Valid e v ks) :
    mismatch ((events e ks).map eventView)
      ((derivationAt e 0 v ks).map.map (decisionView (placeOf e))).reverse = none := by
  rw [events_places h 0]; exact mismatch_self _

/-- The map of a reading of `t`, as places in the program `e`. -/
def placesOf {a : Ty} (e : Tm [] a) (t : Cleap.Trace.L a) (ks : List Bool) : List (Option Nat × Bool) :=
  ((Cleap.Trace.whole a t [] ks).map.map (decisionView (placeOf e))).reverse

/-- **The first wrong place, named**: at the first event the source chooses at 1, and this at 2. -/
example : mismatch ((events p5 [false, true]).map eventView) (placesOf p5 exchanged [false, true]) =
    some (0, some 1, some 2) := by decide
/-- The two errors of T2 together: the second event is the source's choice 2, and the wrong
translation decides an identity that the right one doesn't have. -/
example : mismatch ((events whole [false, false, false]).map eventView)
    (placesOf whole (target wholeM 0) [false, false, false]) = some (1, some 2, none) := by decide

/-- An identity that the translation of `p5` doesn't make has no place, so a fault with one is named too
(`Tm.place_outside`). -/
example : (placeOf p5 (.prog [0]), placeOf p5 (.prog [1]), placeOf p5 (.prog [999])) =
    (some 1, some 2, none) := rfl

/-- The bound may be generous: the enumeration goes no further than the traces do. -/
example : (traces p5 1000).map List.length = some 4 := rfl

/-! ## T8: the same fuel isn't promised

A failure beside a choice that needs one level of fuel. A pair is read from left to right, so at fuel 0
one order meets the failure and is exhausted, and the other is cut. This is why statements about a count
suppose that the search was exhaustive. To be run again before any change of the order of search. -/

/-- A choice that is there from fuel 1 on. -/
def slow : KicsLean.Program KicsLean.Bool.L := fun n s => match n with
  | 0 => .cut
  | _ + 1 => .choice (Supply.id s) [0, 0] fun | 0 => .false | _ => .true

def failFirst : KicsLean.Program (KicsLean.Pair.L KicsLean.Bool.L KicsLean.Bool.L) := fun n s =>
  .mk .fail (slow n s)
def slowFirst : KicsLean.Program (KicsLean.Pair.L KicsLean.Bool.L KicsLean.Bool.L) := fun n s =>
  .mk (slow n s) .fail

theorem t8_fuel0 : (KicsLean.searchAt failFirst 0 10).flags.exhaustive = true ∧
    (KicsLean.searchAt slowFirst 0 10).flags.narrowingCut = true := by decide +kernel
theorem t8_fuel1 : (KicsLean.searchAt failFirst 1 10).flags.exhaustive = true ∧
    (KicsLean.searchAt slowFirst 1 10).flags.exhaustive = true := by decide +kernel
theorem t8_none : ∀ n, n < 2 → (KicsLean.searchAt failFirst n 10).answers.length = 0 ∧
    (KicsLean.searchAt slowFirst n 10).answers.length = 0 := by decide +kernel

/-! ## K9: the same program in the present source -/

example : source p4 = .let_ .coin (.pair (.var .here) (.var .here)) := rfl
example : source twice = .pair .coin .coin := rfl

/-- `(false, true)` isn't a value of the shared choice, since it has no trace. -/
theorem p4_not : ¬ Source.Derives .nil (.let_ .coin (.pair (.var .here) (.var .here)))
    (.pair .zero .one) := fun h => by
  obtain ⟨ks, hk⟩ := (trace_iff_derives p4 (false, true)).mpr h
  have ht : traces p4 1 = some [([false], (false, false)), ([true], (true, true))] := rfl
  exact List.not_mem_nil ((tracesOf_mem ht (false, true) ks).mpr hk)

/-! ## K6: the translation against the generator

`gen` puts the generator's own types and functions in the place that `kics` has in the theorems. The
translation `tr` is the same, so what is compared is what the theorems speak of. -/

namespace Gen

def L : Ty → Type
  | .bit => Bool.L
  | .pair a b => Prod.L (L a) (L b)

instance instNonDet : (a : Ty) → KicsLean.NonDet (L a)
  | .bit => inferInstanceAs (KicsLean.NonDet Bool.L)
  | .pair a b => inferInstanceAs (KicsLean.NonDet (Prod.L (L a) (L b)))

@[logic] def if' {α : Type} (e₀ e₁ : α) (c : Bool) : α := match c with | false => e₀ | true => e₁
@[logic] def fst' {α β : Type} (p : α × β) : α := match p with | (a, _) => a
@[logic] def snd' {α β : Type} (p : α × β) : β := match p with | (_, b) => b

end Gen

/-- The generator's runtime. -/
def gen : Runtime where
  L := Gen.L
  lit := fun
    | false => Bool.L.false
    | true => Bool.L.true
  choice2 := Cleap.choice2
  ite lvl e₀ e₁ c := Gen.if'.L lvl (e₀ ()) (e₁ ()) c
  pair := Prod.L.mk
  fst := Gen.fst'.L
  snd := Gen.snd'.L

@[logic] def pick : Bool := false <|> true
@[logic] def gBoth : Bool × Bool := (pick, pick)
@[logic] def gShared : Bool × Bool := let x := (false <|> true); (x, x)
@[logic] def gTwo : Bool × Bool := (false <|> true, false <|> true)
@[logic] def gNested : Bool := (false <|> true) <|> true
@[logic] def gFst : Bool := let p := (pick, pick); match p with | (a, _) => a
@[logic] def gSnd : Bool := match ((false <|> true), (true <|> false)) with | (_, b) => b
@[logic] def param (y : Bool) : Bool × Bool := (y <|> true, y)
@[logic] def gParam : Bool × Bool := let x := (false <|> true); param x
@[logic] def gIf : Bool :=
  match (false <|> true) with | true => (true <|> true) | false => (false <|> true)

/-- Two uses of code: two numbers, and the code's own numbers below each. -/
example : gBoth.L = program gen twice := rfl
/-- A `let` whose name is used twice: one number. -/
example : gShared.L = program gen p4 := rfl
/-- Two choices in one body: two numbers, from left to right. -/
example : gTwo.L = program gen p5 := rfl
/-- A choice comes after its alternatives. -/
example : gNested.L = program gen (.choice 2 (coin 1) (.lit true)) := rfl
/-- Code with a free name: its environment is that of its definition. -/
example : gParam.L = program gen
    (.letS (coin 1) (.letN (.pair (.choice 2 (.var .here) (.lit true)) (.var .here)) (.call .here))) :=
  rfl
/-- The projections, at some level: the generator writes its own function for each `match`. -/
example (s : Supply) : gFst.L 2 s = program gen
    (.letN (coin 1) (.letS (.pair (.call .here) (.call .here)) (.fst (.var .here)))) 2 s := rfl
example (s : Supply) : gSnd.L 2 s = program gen
    (.snd (.pair (coin 1) (.choice 2 (.lit true) (.lit false)))) 2 s := rfl
/-- `if`: the condition, then the branches in the order of the constructors. Each alternative of the
condition agrees by `rfl`; for the function that holds them, function extensionality. -/
example (s : Supply) : gIf.L 2 s = program gen
    (.ite (coin 1) (coin 2) (.choice 3 (.lit true) (.lit true))) 2 s :=
  congrArg (Bool.L.choice _ _) (funext fun
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl)

/-! ## T9: a client with a normalizer of its own

The owner's law is about the owner's normalizer. In a client that has another one for the same type, a
count is refused, by the message that names the law; a search goes on, with the client's. -/

namespace Client

/-- A normalizer that reads nothing but failure. It is well typed. -/
@[reducible] def blind : KicsLean.Normalize Bool.L where
  probe _ _ := .fail

section Competing
attribute [local instance high] blind

/-- The search runs, with the client's normalizer. -/
example : (KicsLean.searchAt gNested.L 2 10).answers.length = 0 := by decide +kernel

/--
error: count gate: `Cleap.Tests.TraceCount.gNested` is refused: its result type `Bool.L` has no instance of `KicsLean.OpenSteps`, the law of the row `counting` in the owners' contract (Cleap/Std/Contract.lean). Without it a search may report one path twice. The owner of a type `T` that is connected to a reference type provides it by `instance : KicsLean.OpenSteps T.L := KicsLean.Transport.openSteps T.L.refMaps`
-/
#guard_msgs in
count_gate gNested := fun _ => .up

end Competing

/-- Without it, the law is found. -/
example : KicsLean.OpenSteps Bool.L := inferInstance

end Client

end Cleap.Tests.TraceCount
