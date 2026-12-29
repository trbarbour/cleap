import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M171Client
import Cleap.Bridge.M183Seek

/-!
# Cleap.Bridge.M183Client: queries that use an input or a name several times, and a command (step M183, an experiment)

doc/TASK-LEAN-AFTER-1379.md M183; doc/reports/REPORT-M183.md. `#logic_m183 x := b, y, ans` prints the reply to `ans` with how input `y` has to change once `x` is `b`. It is for the tests and isn't offered to users. Step M171's desks are used too.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M183Client

/-- `each` is in both names. It counts double in the guard on `both`, and once in the guard on `s`. -/
@[logic] def twice : N :=
  let each : N := free; let most : N := free; let need : N := free
  let x : N := free
  let s : N := add x each
  let both : N := add s s
  atom!(both ≤ most) &> atom!(need ≤ s) &> atom!(x ≤ 4) &> both
#logic_graph twice public each most need
#logic_neg_table twice rules [guardAtom, letFree]

/-- `extra` is on both sides of the second guard, inside of names, and cancels out. The result doesn't have it. -/
@[logic] def cancels : N :=
  let extra : N := free; let lo : N := free; let hi : N := free
  let x : N := free; let y : N := free
  let left : N := add x extra
  let right : N := add extra y
  atom!(lo ≤ x) &> atom!(left ≤ right) &> atom!(y ≤ hi) &> add x y
#logic_graph cancels public extra lo hi
#logic_neg_table cancels rules [guardAtom, letFree]

/-- Two inputs that play different parts and may have the same number. -/
@[logic] def seesaw : N :=
  let left : N := free; let right : N := free
  let x : N := free
  let sum : N := add x left
  atom!(sum ≤ 6) &> atom!(right ≤ x + x + 3) &> sum
#logic_graph seesaw public left right
#logic_neg_table seesaw rules [guardAtom, letFree]

/-- Hours and money: at least `hours` hours at 15 or 20 an hour, for at most `money`, and at most 5 hours at 15. A unit of one can't be weighed against a unit of the other. -/
@[logic] def shift : N :=
  let hours : N := free; let money : N := free
  let a : N := free; let b : N := free
  let all : N := add a b
  atom!(hours ≤ all) &> atom!(a ≤ 5) &> atom!(15 * a + 20 * b ≤ money) &> all
#logic_graph shift public hours money
#logic_neg_table shift rules [guardAtom, letFree]

/-- Crates of six under a lid, as in step M172, with a name for the filling. The numbers that help have gaps. -/
@[logic] def crates : N :=
  let size : N := free; let lid : N := free
  let x : N := free
  let two : N := add x x
  let full : N := add two (add two two)
  let all : N := add full lid
  atom!(all = size) &> atom!(1 ≤ x) &> atom!(x ≤ 3) &> atom!(lid ≤ 4) &> all
#logic_graph crates public size lid
#logic_neg_table crates rules [guardAtom, letFree]

/-! ## The command -/

open Lean Elab in
/-- `#logic_m183 x := b, y, ans`: the reply to `ans`, with how its input `y` has to change once `x` is `b`. -/
elab "#logic_m183 " x:ident " := " b:num ", " y:ident ", " e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do
      let a ← NegShow.ask e NegFind.findCmd
      let named (x : Ident) := do return (x.getId.eraseMacroScopes.toString, ← withRef x (NegFind.Change.named a x.getId))
      let (x, y) := (← named x, ← named y)
      match ← NegFind.respond a with
      | .done r => logInfo (← M183Seek.replyText a x b.getNat y r NegFind.commandLimits)
      | r => r.say NegFind.findCmd

end Cleap.Bridge.M183Client
