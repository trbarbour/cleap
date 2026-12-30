import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegFind
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.M192Seek

/-!
# Cleap.Bridge.M192Client: queries with a name like an input's, and queries that aren't read (step M192, an experiment)

doc/TASK-LEAN-AFTER-1440.md M192; doc/reports/REPORT-M192.md. `#logic_m192 x := b, y, ans` prints the reply to `ans` with how input `y` has to change once `x` is `b`. It is for the tests and isn't offered to users.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M192Client

/-- **A named sum that shadows an input.** After its line `size` is the input and `x` together. In a request `size` is still the input: a sum isn't something that the user can set. -/
@[logic] def shadow : N :=
  let size : N := free; let lid : N := free
  let x : N := free
  let size : N := add size x
  atom!(size ≤ lid) &> atom!(3 ≤ x) &> size
#logic_graph shadow public size lid
#logic_neg_table shadow rules [guardAtom, letFree]

/-- The same query with another name for the sum. -/
@[logic] def clear : N :=
  let size : N := free; let lid : N := free
  let x : N := free
  let all : N := add size x
  atom!(all ≤ lid) &> atom!(3 ≤ x) &> all
#logic_graph clear public size lid
#logic_neg_table clear rules [guardAtom, letFree]

/-- **The same guards without a name**: the quick reader takes this one. -/
@[logic] def flat : N :=
  let size : N := free; let lid : N := free
  let x : N := free
  atom!(size + x ≤ lid) &> atom!(3 ≤ x) &> x
#logic_graph flat public size lid
#logic_neg_table flat rules [guardAtom, letFree]

/-- **A case on an unknown**, which neither reader takes. -/
@[logic] def cased : N :=
  let size : N := free; let lid : N := free
  let x : N := free
  atom!(size + x ≤ lid) &> atom!(3 ≤ x) &> (match x with | .zero => x | .succ w => w)
#logic_graph cased public size lid
#logic_neg_table cased rules [guardAtom, letFree]

/-! ## The command -/

open Lean Elab in
/-- `#logic_m192 x := b, y, ans`: the reply to `ans`, with how its input `y` has to change once `x` is `b`. -/
elab "#logic_m192 " x:ident " := " b:num ", " y:ident ", " e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do
      let a ← NegShow.ask e NegFind.findCmd
      let named (x : Ident) := do return (x.getId.eraseMacroScopes.toString, ← withRef x (NegFind.Change.named a x.getId))
      let (x, y) := (← named x, ← named y)
      match ← NegFind.respond a with
      | .done r => logInfo (← M192Seek.replyText a x b.getNat y r NegFind.commandLimits)
      | r => r.say NegFind.findCmd

end Cleap.Bridge.M192Client
