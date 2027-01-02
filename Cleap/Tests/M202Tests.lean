import Cleap.Bridge.AddRefRec
import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M202Tests: names that have unknowns of their own (steps M202 and M202A)

doc/TASK-LEAN-AFTER-1508.md M202; doc/reports/REPORT-M202.md, doc/reports/REPORT-M202A.md. `#logic_neg_find` reads a query once more, with the unknowns and guards of its names in front, if it has no answer otherwise. The kernel checks the reply on the query as it was written.
-/

open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Var Env Val Total Derives Rel)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M202Front (front needs over Same)

namespace Cleap.Tests.M202Tests

/-! ## One name used twice

`y` is one number, so `y + y` is even. -/

@[logic] def twice : N :=
  let sum : N := free
  let y : N := (let z : N := free; atom!(z ≤ sum) &> atom!(3 ≤ z) &> z)
  Cleap.Std.add y y
#guard_msgs (drop info) in #logic_graph twice public sum
#guard_msgs (drop info) in #logic_neg_table twice rules [guardAtom, letFree, freeN]
def runT : RunReport twice.ctx twice.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 6, with z = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find twice.replyAny (Request.any (twice.input 5)) runT
/--
info: no result at this input, since these can't hold together:
  guard 1: z ≤ 2
  guard 2: 3 ≤ z
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find twice.replyAny (Request.any (twice.input 2)) runT
/--
info: has a result: 8, with z = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find twice.reply (Request.value (twice.input 5) (.ofNat 8)) runT
/--
info: this value is excluded, since these can't hold together:
  the requested value: 2·z ≤ 7
  the requested value: 7 ≤ 2·z
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find twice.reply (Request.value (twice.input 5) (.ofNat 7)) runT

/-! ## Two names, each with a `z` of its own

Now 7 is a result: the two numbers are independent. -/

@[logic] def two : N :=
  let sum : N := free
  let y : N := (let z : N := free; atom!(z ≤ sum) &> atom!(3 ≤ z) &> z)
  let w : N := (let z : N := free; atom!(z ≤ sum) &> atom!(3 ≤ z) &> z)
  Cleap.Std.add y w
#guard_msgs (drop info) in #logic_graph two public sum
#guard_msgs (drop info) in #logic_neg_table two rules [guardAtom, letFree, freeN]
def runW : RunReport two.ctx two.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 7, with z = 4 and z#2 = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find two.reply (Request.value (two.input 5) (.ofNat 7)) runW
/--
info: this value is excluded, since these can't hold together:
  guard 2: 3 ≤ z
  guard 4: 3 ≤ z#2
  the requested value: z + z#2 ≤ 5
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find two.reply (Request.value (two.input 5) (.ofNat 5)) runW

/-! ## Shadowing

The `z` of `y` hides the outer one, inside `y` only. -/

@[logic] def hidden : N :=
  let sum : N := free
  let z : N := free
  let y : N := (let z : N := free; atom!(z + 4 ≤ sum) &> z)
  atom!(sum ≤ z) &> atom!(z ≤ 9) &> Cleap.Std.add z y
#guard_msgs (drop info) in #logic_graph hidden public sum
#guard_msgs (drop info) in #logic_neg_table hidden rules [guardAtom, letFree, freeN]
def runH : RunReport hidden.ctx hidden.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 6, with z = 6 and z#2 = 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find hidden.replyAny (Request.any (hidden.input 6)) runH
/--
info: has a result: 11, with z = 9 and z#2 = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find hidden.reply (Request.value (hidden.input 6) (.ofNat 11)) runH
/--
info: this value is excluded, since these can't hold together:
  guard 1: z#2 ≤ 2
  guard 3: z ≤ 9
  the requested value: 12 ≤ z + z#2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find hidden.reply (Request.value (hidden.input 6) (.ofNat 12)) runH
/--
info: no result at this input, since these can't hold together:
  guard 1: z#2 + 1 ≤ 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find hidden.replyAny (Request.any (hidden.input 3)) runH

/-! ## An alternative beside, with the same spelling -/

@[logic] def beside : N :=
  let sum : N := free
  (let y : N := (let z : N := free; atom!(sum + 1 ≤ z) &> atom!(z ≤ 4) &> z); Cleap.Std.add y y) <|> (let z : N := free; atom!(z + 2 = sum) &> z)
#guard_msgs (drop info) in #logic_graph beside public sum
#guard_msgs (drop info) in #logic_neg_table beside rules [guardAtom, letFree, alternatives, freeN]
def runB : RunReport beside.ctx beside.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 1, by alternative 2 of 2, with z = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find beside.replyAny (Request.any (beside.input 3)) runB
/--
info: has a result: 3, by alternative 2 of 2, with z = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find beside.replyAny (Request.any (beside.input 5)) runB
/--
info: has a result: 1, by alternative 2 of 2, with z = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find beside.reply (Request.value (beside.input 3) (.ofNat 1)) runB
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 1: 4 ≤ z
  the requested value: 2·z ≤ 7
alternative 2 of 2, since these can't hold together:
  guard 1: z ≤ 1
  the requested value: 7 ≤ z
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find beside.reply (Request.value (beside.input 3) (.ofNat 7)) runB

/-! ## A name that isn't needed

The guard of `y` can't hold, but no result of the first alternative asks for `y`. So `y` stays where it is, and the alternative has the result of `z`. -/

@[logic] def idle : N :=
  let sum : N := free
  (let z : N := free; let y : N := (let w : N := free; atom!(w + 1 ≤ w) &> w); atom!(z = sum) &> (match z with | .zero => y | .succ _ => z)) <|>
    (let z : N := free; let _y : N := (let w : N := free; atom!(w + 1 ≤ w) &> w); atom!(z = sum) &> z) <|>
    (let y : N := (let z : N := free; atom!(z = sum + 1) &> z); Cleap.Std.add y y)
#guard_msgs (drop info) in #logic_graph idle public sum
#guard_msgs (drop info) in #logic_neg_table idle rules [guardAtom, letFree, alternatives, freeN]
def runI : RunReport idle.ctx idle.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 2, by alternative 2 of 3, with z = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find idle.replyAny (Request.any (idle.input 2)) runI
/--
info: has a result: 6, by alternative 3 of 3, with z = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find idle.reply (Request.value (idle.input 2) (.ofNat 6)) runI
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 4, since these can't hold together:
  guard 2: 1 ≤ 0
alternative 2 of 4, since these can't hold together:
  guard 2: z ≤ 2
  the requested value: 5 ≤ z
alternative 3 of 4, since these can't hold together:
  guard 1: z ≤ 2
  the requested value: 5 ≤ z
alternative 4 of 4, since these can't hold together:
  guard 1: 3 ≤ z
  the requested value: 2·z ≤ 5
the query matches on a number, and each alternative here has one of its cases:
  alternative 1 of 4: alternative 1 of the query's 3, number 1 is 0
  alternative 2 of 4: alternative 1 of the query's 3, number 1 is a successor
  alternative 3 of 4: alternative 2 of the query's 3
  alternative 4 of 4: alternative 3 of the query's 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find idle.reply (Request.value (idle.input 2) (.ofNat 5)) runI

/-! ## A match inside a name

It is read with a case for each value (step M226A). -/

@[logic] def matched : N :=
  let sum : N := free
  let y : N := (let z : N := free; atom!(z ≤ sum) &> (match z with | .zero => z | .succ w => w))
  Cleap.Std.add y y
#guard_msgs (drop info) in #logic_graph matched public sum
#guard_msgs (drop info) in #logic_neg_table matched rules [guardAtom, letFree, freeN]
def runM : RunReport matched.ctx matched.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 0, by alternative 1 of 2, with z = 0
the query matches on a number, and each alternative here has one of its cases:
  alternative 1 of 2: number 1 is 0
  alternative 2 of 2: number 1 is a successor
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find matched.replyAny (Request.any (matched.input 3)) runM

/-! ## How an input has to change

This is read from the same second reading (step M211A). `M211Tests` has more of it. -/

/--
info: no result at this input, since these can't hold together:
  guard 1: z ≤ 2
  guard 2: 3 ≤ z
sum: exactly 1 more is enough (3)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := sum) twice.replyAny (Request.any (twice.input 2)) runT

/-! ## Only where it is needed

`beside` at 5 has an answer in the alternative that is read as it was written, so there is no second reading. At 3 there is one, and what is known of the second alternative is kept: `z` is searched once. -/

open Lean Meta Elab Term in
/-- The stages of a reply, in their order. -/
def stages (e : Term) : TermElabM Unit := do
  let seen ← IO.mkRef (#[] : Array M144Stops.Stage)
  let _ ← NegFind.respond (← NegShow.ask e NegFind.findCmd) (watch := fun s => seen.modify (·.push s))
  logInfo (", ".intercalate ((← seen.get).toList.map fun s => ((repr s).pretty.splitOn ".").getLast!))

/--
info: request, search, check
-/
#guard_msgs in
run_elab stages (← `(beside.replyAny (Request.any (beside.input 5)) runB))
/--
info: request, search, search, check
-/
#guard_msgs in
run_elab stages (← `(beside.reply (Request.value (beside.input 3) (.ofNat 7)) runB))

/-! What is known of an alternative is kept only for the same rows, under the names of the second reading. -/

open Cleap.Bridge.M178Find (Way Part again) in
example (l : NegFind.Lacking) (w : Way) : again [(some ⟨["z"], []⟩, .no l)] (some ⟨["z#2"], []⟩) = .inl (.no { l with names := ["z#2"] }) ∧ again [(some ⟨["z"], []⟩, .no l)] (some ⟨["w", "z"], []⟩) = .inr ⟨["w", "z"], []⟩ ∧
    again [(none, .unread)] (some w) = .inr w ∧ again [(some w, .no l)] none = .inl .unread := ⟨rfl, rfl, rfl, rfl⟩

/-! ## The move by itself -/

/-- `let y := (guard; free); 5` with a guard that can't hold: moving the guard would lose the result 5. -/
def lazyName : Tm [.nat] .nat := .let_ (.guard (.atom .le [] 1) (.var .here)) (.var (.there .here))
example : front lazyName = lazyName := rfl
example : over (.guard (.atom .le [] 1) (.var .here)) (.var (.there .here)) = (.guard (.atom .le [] 1) (.let_ (.var .here) (.var (.there .here))) : Tm [.nat] .nat) := rfl

/-- **What `needs` is for**: with that guard in front, the results aren't the same. -/
example : ¬ Same (.cons (.ofNat 5) .nil) lazyName (.guard (.atom .le [] 1) (.let_ (.var .here) (.var (.there .here)))) := by
  intro h
  have five : Derives (.cons (.ofNat 5) .nil) lazyName (.ofNat 5) := .let_ .bot (Derives.var_iff.mpr (Cleap.Source.Le.refl _))
  obtain ⟨hc, _⟩ := (Derives.guard_iff.mp ((h _ (Total.ofNat 5)).mpr five)).resolve_left (by decide)
  obtain ⟨s, hs, hr⟩ := Derives.atom_one_iff.mp hc
  cases hs
  revert hr
  decide

/-- `let y := (let z := free; z); y + x ≤ 3 &> y`, where `x` is outside: after the move `x` is one place further out. -/
example : front (.let_ (.let_ .free (.var .here)) (.guard (.atom .le [(1, .here), (1, .there .here)] (-3)) (.var .here)) : Tm [.nat] .nat) =
    .let_ .free (.let_ (.var .here) (.guard (.atom .le [(1, .here), (1, .there (.there .here))] (-3)) (.var .here))) := rfl

/-! ## The theorems -/

/--
info: 'Cleap.Bridge.M202Front.same_front' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.M202Front.same_front
/--
info: 'Cleap.Bridge.M202Front.yes_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.M202Front.yes_iff
/--
info: 'Cleap.Bridge.M202Front.count_front' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cleap.Bridge.M202Front.count_front

end Cleap.Tests.M202Tests
