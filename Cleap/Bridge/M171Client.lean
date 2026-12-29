import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind
import Cleap.Bridge.M171Seek

/-!
# Cleap.Bridge.M171Client: desks that name their totals, and a command that says how an input has to change (step M171, an experiment)

doc/TASK-LEAN-AFTER-1314.md M171; doc/reports/REPORT-M171.md. The same desk in three forms: `shared` gives names to sums and uses them in several guards, `written` has each sum written out in the guards,
and `explicit` has an unknown of its own for each total, with an equation. `named` and `direct` are those of step LU7's session.

`#logic_m171 x, ans` prints the reply to `ans` with how its input `x` has to change. It is for the tests and isn't offered to users.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M171Client

/-! ## Step LU7's two ways to ask for a total -/

@[logic] def named : N :=
  let needMon : N := free
  let aMon : N := free; let aTue : N := free; let bMon : N := free; let bTue : N := free
  let total : N := free
  atom!(aMon ≤ 4) &> atom!(aTue ≤ 4) &> atom!(bMon ≤ 4) &> atom!(bTue ≤ 2) &>
  atom!(needMon ≤ aMon + bMon) &> atom!(4 ≤ aTue + bTue) &>
  atom!(aMon + aTue + bMon + bTue = total) &> total

@[logic] def direct : N :=
  let needMon : N := free
  let aMon : N := free; let aTue : N := free; let bMon : N := free; let bTue : N := free
  atom!(aMon ≤ 4) &> atom!(aTue ≤ 4) &> atom!(bMon ≤ 4) &> atom!(bTue ≤ 2) &>
  atom!(needMon ≤ aMon + bMon) &> atom!(4 ≤ aTue + bTue) &>
  add (add aMon aTue) (add bMon bTue)

/-! ## A desk with a budget. Monday may have at most `lead` hours more than Tuesday -/

/-- `mon`, `tue` and `all` are names for sums. `mon` is used in the guards 5 and 8, and in `all`. -/
@[logic] def shared : N :=
  let needMon : N := free; let budget : N := free; let lead : N := free
  let aMon : N := free; let aTue : N := free; let bMon : N := free; let bTue : N := free
  let mon : N := add aMon bMon
  let tue : N := add aTue bTue
  let all : N := add mon tue
  atom!(aMon ≤ 4) &> atom!(aTue ≤ 4) &> atom!(bMon ≤ 4) &> atom!(bTue ≤ 2) &>
  atom!(needMon ≤ mon) &> atom!(4 ≤ tue) &> atom!(all ≤ budget) &> atom!(mon ≤ tue + lead) &> all

@[logic] def written : N :=
  let needMon : N := free; let budget : N := free; let lead : N := free
  let aMon : N := free; let aTue : N := free; let bMon : N := free; let bTue : N := free
  atom!(aMon ≤ 4) &> atom!(aTue ≤ 4) &> atom!(bMon ≤ 4) &> atom!(bTue ≤ 2) &>
  atom!(needMon ≤ aMon + bMon) &> atom!(4 ≤ aTue + bTue) &> atom!(aMon + bMon + aTue + bTue ≤ budget) &> atom!(aMon + bMon ≤ aTue + bTue + lead) &>
  add (add aMon bMon) (add aTue bTue)

@[logic] def explicit : N :=
  let needMon : N := free; let budget : N := free; let lead : N := free
  let aMon : N := free; let aTue : N := free; let bMon : N := free; let bTue : N := free
  let mon : N := free; let tue : N := free; let all : N := free
  atom!(aMon ≤ 4) &> atom!(aTue ≤ 4) &> atom!(bMon ≤ 4) &> atom!(bTue ≤ 2) &>
  atom!(mon = aMon + bMon) &> atom!(tue = aTue + bTue) &> atom!(all = mon + tue) &>
  atom!(needMon ≤ mon) &> atom!(4 ≤ tue) &> atom!(all ≤ budget) &> atom!(mon ≤ tue + lead) &> all

/-! ## Numbers that help here and there, and none at all -/

/-- Crates of six: `size` is 6 times `x`, for an `x` from 1 to 3. So 6, 12 and 18 have a result. `size` is in a name too. -/
@[logic] def crates : N :=
  let size : N := free
  let x : N := free
  let two : N := add x x
  let six : N := add two (add two two)
  let spare : N := add size size
  atom!(six = size) &> atom!(x ≤ 3) &> atom!(1 ≤ x) &> atom!(spare = six + six) &> spare

/-- Twice `x` is odd, whatever `extra` is. -/
@[logic] def odd : N :=
  let extra : N := free
  let x : N := free
  let y : N := free
  let two : N := add x x
  let sum : N := add two extra
  atom!(two = y + y + 1) &> atom!(extra ≤ sum) &> sum

/-- `half` isn't read by the rows: its value is a `match`. The guard before it is, and fails at 5. -/
@[logic] def partly : N :=
  let lo : N := free
  let x : N := free
  atom!(lo ≤ x) &> atom!(x ≤ 3) &>
  let low : N := match x with
    | .zero => .zero
    | .succ k => k
  atom!(low ≤ 2) &> low

#logic_graph named public needMon
#logic_neg_table named rules [guardAtom, letFree]
#logic_graph direct public needMon
#logic_neg_table direct rules [guardAtom, letFree]
#logic_graph shared public needMon budget lead
#logic_neg_table shared rules [guardAtom, letFree]
#logic_graph written public needMon budget lead
#logic_neg_table written rules [guardAtom, letFree]
#logic_graph explicit public needMon budget lead
#logic_neg_table explicit rules [guardAtom, letFree]
#logic_graph crates public size
#logic_neg_table crates rules [guardAtom, letFree]
#logic_graph odd public extra
#logic_neg_table odd rules [guardAtom, letFree]
#logic_graph partly public lo
#logic_neg_table partly rules [guardAtom, letFree]

/-- What a table's search does isn't asked here. -/
def run {α : Type} {S} {P} : RunReport (α := α) S P := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-! ## The command -/

open Lean Elab in
/-- `#logic_m171 x, ans`: the reply to `ans`, with how its input `x` has to change. -/
elab "#logic_m171 " x:ident ", " e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do
      let a ← NegShow.ask e NegFind.findCmd
      let i ← withRef x (NegFind.Change.named a x.getId)
      match ← NegFind.respond a with
      | .done r => logInfo (← M171Seek.replyText a x.getId.eraseMacroScopes.toString i r NegFind.commandLimits)
      | r => r.say NegFind.findCmd

end Cleap.Bridge.M171Client
