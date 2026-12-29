import Cleap.Bridge.LU3Client
import Cleap.Bridge.NegFind
import Cleap.Bridge.M172Seek

/-!
# Cleap.Bridge.M172Client: the six desks that no single input can repair, boxes with a lid, and a command (step M172, an experiment)

doc/TASK-LEAN-AFTER-1314.md M172; doc/reports/REPORT-M172.md. `#logic_m172 x := b, y, ans` prints the reply to `ans` with how input `y` has to change once `x` is `b`. It is for the tests and isn't offered to users.
-/

open Cleap.Std
open Cleap.Bridge.NegTable Cleap.Bridge.LU3Client

namespace Cleap.Bridge.M172Client

/-! ## Step M167's six desks, under the names of its record -/

/-- `laTue=2 lbTue=1 lbThu=5`: Ben has 5 hours to work on Thursday, but at most 4, and 2 and 1 on Tuesday, but nothing at most. -/
def d424 : Desk := { base with least := ⟨0, 2, 0, 0, 0, 1, 3, 5, 0, 0, 0, 0⟩ }
/-- `budget=56 lcWed=5 mbWed=1` -/
def d427 : Desk := { base with budget := 56, least := ⟨0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 5, 0⟩, most := ⟨4, 3, 4, 2, 3, 0, 1, 4, 2, 4, 3, 2⟩ }
/-- `ada=11 cyn=3 lcThu=5` -/
def d428 : Desk := { base with ada := 11, cyn := 3, least := ⟨0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 5⟩ }
/-- `needThu=9 budget=56 lcThu=3` -/
def d439 : Desk := { base with needThu := 9, budget := 56, least := ⟨0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3⟩ }
/-- `needMon=11 mbWed=0` -/
def d452 : Desk := { base with needMon := 11, most := ⟨4, 3, 4, 2, 3, 0, 0, 4, 2, 4, 3, 2⟩ }
/-- `ben=5 lbWed=8` -/
def d472 : Desk := { base with ben := 5, least := ⟨0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0⟩ }

/-! ## Boxes with a lid: a size of `6x + lid`, with one to three boxes and a lid of at most 4. So two sizes can be equally near -/

@[logic] def boxes : N :=
  let size : N := free
  let lid : N := free
  let x : N := free
  atom!(6 * x + lid = size) &> atom!(1 ≤ x) &> atom!(x ≤ 3) &> atom!(lid ≤ 4) &> x
#logic_graph boxes public size lid
#logic_neg_table boxes rules [guardAtom, letFree]
def runX : RunReport boxes.ctx boxes.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-! ## The command -/

open Lean Elab in
/-- `#logic_m172 x := b, y, ans`: the reply to `ans`, with how its input `y` has to change once `x` is `b`. -/
elab "#logic_m172 " x:ident " := " b:num ", " y:ident ", " e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do
      let a ← NegShow.ask e NegFind.findCmd
      let named (x : Ident) := do return (x.getId.eraseMacroScopes.toString, ← withRef x (NegFind.Change.named a x.getId))
      let (x, y) := (← named x, ← named y)
      match ← NegFind.respond a with
      | .done r => logInfo (← M172Seek.replyText a x b.getNat y r NegFind.commandLimits)
      | r => r.say NegFind.findCmd

end Cleap.Bridge.M172Client
