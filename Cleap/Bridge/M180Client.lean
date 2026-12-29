import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.M180Seek
import Cleap.Bridge.NegFind

/-!
# Cleap.Bridge.M180Client: queries with choices, and how one input has to change (step M180, an experiment)

doc/TASK-LEAN-AFTER-1379.md M180; doc/reports/REPORT-M180.md.

`#m180_find (changing := x) e` is `#logic_neg_find (changing := x) e`, but its line about the input is also there for a query with choices. Every other reply is the command's own.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M180Client

/-! ## Two ways to do it -/

/-- Vans for 7, but at least three of them, or cars for 4. At most `most` of them either way. The result is the cost. -/
@[logic] def ride : N :=
  let people : N := free; let most : N := free; let v : N := free
  atom!(v ≤ most) &> ((atom!(people ≤ 7 * v) &> atom!(3 ≤ v) &> v) <|> (atom!(people ≤ 4 * v) &> add v v))
#logic_graph ride public people most
#logic_neg_table ride rules [guardAtom, letFree, guardsClash, alternatives]

/-- Boxes of 6, at most three, or boxes of 10, at most two. So `size` has to be 6, 10, 12, 18 or 20. -/
@[logic] def boxes : N :=
  let size : N := free; let x : N := free
  atom!(1 ≤ x) &> ((atom!(6 * x = size) &> atom!(x ≤ 3) &> x) <|> (atom!(10 * x = size) &> atom!(x ≤ 2) &> add x x))
#logic_graph boxes public size
#logic_neg_table boxes rules [guardAtom, letFree, guardsClash, alternatives]

/-- Twice `x` is odd, or three times `x` is one more than a multiple of 3, whatever `extra` is. -/
@[logic] def odd : N :=
  let extra : N := free; let x : N := free; let y : N := free
  let sum : N := add x extra
  atom!(extra ≤ sum) &> ((atom!(2 * x = 2 * y + 1) &> sum) <|> (atom!(3 * x = 3 * y + 1) &> sum))
#logic_graph odd public extra
#logic_neg_table odd rules [guardAtom, letFree, guardsClash, alternatives]

/-! ## Four, eight and nine alternatives -/

/-- A name for a choice, used twice, and another choice after it. -/
@[logic] def pairUp : N :=
  let lo : N := free; let hi : N := free; let a : N := free; let b : N := free
  atom!(a + 3 = b) &>
  let x : N := (a <|> b)
  let t : N := add x x
  atom!(lo ≤ t) &> atom!(t + a ≤ hi) &> (t <|> (atom!(b ≤ 4) &> add t b))
#logic_graph pairUp public lo hi
#logic_neg_table pairUp rules [guardAtom, letFree, guardsClash, alternatives]

/-- Three named choices. The most is 15, by the last alternative. -/
@[logic] def eight : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(a ≤ 2) &> atom!(b ≤ 5) &>
  let x : N := (a <|> b); let y : N := (a <|> b); let z : N := (a <|> b)
  let t : N := add x (add y z)
  atom!(lo ≤ t) &> t
#logic_graph eight public lo
#logic_neg_table eight rules [guardAtom, letFree, guardsClash, alternatives]

/-- More alternatives than step M178 searches. -/
@[logic] def nine : N :=
  let lo : N := free; let a : N := free; let b : N := free; let c : N := free
  let x : N := (a <|> (b <|> c)); let y : N := (a <|> (b <|> c))
  let t : N := add x y
  atom!(lo ≤ t) &> atom!(a ≤ 3) &> atom!(b ≤ 3) &> atom!(c ≤ 3) &> t
#logic_graph nine public lo
#logic_neg_table nine rules [guardAtom, letFree, guardsClash, alternatives]

/-! ## An alternative whose search stops

`1 ≤ 9 · (a - 3b) ≤ 2` can't hold, but beside the long guard the search uses up its divisions (step M175's trap). Here it only matters once `need` is small enough. The other alternative allows 3. -/

/-- The trap is there from 5 on, so before the 3. It comes first. -/
@[logic] def late : N :=
  let need : N := free; let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ 5) &> atom!(1000000000000 ≤ 200000000009 * a + 1000000000015 * b) &> atom!(9 * a + x ≤ 27 * b + 3) &> atom!(1 ≤ x) &> atom!(27 * b + x ≤ 9 * a) &> a) <|> (atom!(need ≤ a) &> atom!(a ≤ 3) &> a)
#logic_graph late public need
#logic_neg_table late rules [guardAtom, letFree, guardsClash, alternatives]

/-- The same, but the trap comes last. -/
@[logic] def lateLast : N :=
  let need : N := free; let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ a) &> atom!(a ≤ 3) &> a) <|> (atom!(need ≤ 5) &> atom!(1000000000000 ≤ 200000000009 * a + 1000000000015 * b) &> atom!(9 * a + x ≤ 27 * b + 3) &> atom!(1 ≤ x) &> atom!(27 * b + x ≤ 9 * a) &> a)
#logic_graph lateLast public need
#logic_neg_table lateLast rules [guardAtom, letFree, guardsClash, alternatives]

/-- The trap is there from 2 on, so behind the 3. It doesn't matter for the nearest number. -/
@[logic] def behind : N :=
  let need : N := free; let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ 2) &> atom!(1000000000000 ≤ 200000000009 * a + 1000000000015 * b) &> atom!(9 * a + x ≤ 27 * b + 3) &> atom!(1 ≤ x) &> atom!(27 * b + x ≤ 9 * a) &> a) <|> (atom!(need ≤ a) &> atom!(a ≤ 3) &> a)
#logic_graph behind public need
#logic_neg_table behind rules [guardAtom, letFree, guardsClash, alternatives]

/-- No other alternative helps downwards. -/
@[logic] def alone : N :=
  let need : N := free; let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ 5) &> atom!(1000000000000 ≤ 200000000009 * a + 1000000000015 * b) &> atom!(9 * a + x ≤ 27 * b + 3) &> atom!(1 ≤ x) &> atom!(27 * b + x ≤ 9 * a) &> a) <|> (atom!(9 ≤ need) &> atom!(need ≤ a) &> a)
#logic_graph alone public need
#logic_neg_table alone rules [guardAtom, letFree, guardsClash, alternatives]

/-- What a table's search does isn't asked here. -/
def run {α : Type} {S} {P} : RunReport (α := α) S P := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-! ## The private command -/

open Lean Meta Elab Command in
elab "#m180_find " "(" &"changing" " := " x:ident ") " e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e NegFind.findCmd
      let i ← NegFind.Change.named a x.getId
      match ← NegFind.respond a with
      | .done r => logInfo (← M180Seek.replyText a (toString x.getId) i r NegFind.commandLimits)
      | r => r.say NegFind.findCmd

end Cleap.Bridge.M180Client
