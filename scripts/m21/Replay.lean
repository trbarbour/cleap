import Measure

/-!
# Every result as a theorem, checked by the kernel (step M21, M21.4)

`replay.sh DIR` runs this file on DIR/seek. For each result it adds the theorem `Derives .nil (query n s) (.ofNat v)`, whose proof is
`reachOk_sound` with the numbers and `rfl`: the kernel evaluates the guards and the result in the term. Numbers that don't check are an error, and
so is an axiom other than `propext` and `Quot.sound`. Beside it, the search itself is evaluated by the kernel where it took at most 500 units. It
prints microseconds and the nodes of the proof.
-/

open Lean Meta Elab Command
open Cleap.Bridge.M21Client (query)
open Cleap.Bridge.M21Point

namespace M21Replay

def parse (text : String) : TermElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `term text with
  | .ok s => return s
  | .error e => throwError e

def elab' (text : String) (type : Expr) : TermElabM Expr := do
  let e ← Term.elabTermEnsuringType (← parse text) type
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

def replay (file : System.FilePath) : TermElabM Unit := do
  let mut k := 0
  for line in ← IO.FS.lines file do
    let [name, v, _, _, "found", side, numbers, units, _, _, n, s] := line.splitOn "\t" | continue
    let request := s!".nil (query {n} {s}) (.ofNat {v})"
    let type ← elab' s!"Cleap.Source.Derives {request}" (mkSort .zero)
    let outermost := s!"(({numbers} : List Nat).reverse)"
    let ok ← elab' s!"Cleap.Bridge.ValueAnswer.reachOk {outermost} {request} = true" (mkSort .zero)
    let reach ← mkAppM ``Cleap.Bridge.ValueAnswer.reachOk_sound #[mkExpectedPropHint (← mkEqRefl (mkConst ``true)) ok]
    let value ← mkAppM ``Cleap.Bridge.NegTable.Reaches.derives #[reach]
    let thm := Name.mkSimple s!"result{k}"
    let t0 ← IO.monoNanosNow
    -- the kernel, in this thread: an error is thrown here
    let env ← ofExceptKernelException <| (← getEnv).addDeclCore 0 0 (.thmDecl { name := thm, levelParams := [], type, value }) none
    let t1 ← IO.monoNanosNow
    setEnv env
    for ax in ← collectAxioms thm do
      unless [``propext, ``Quot.sound].contains ax do throwError "{name} at {v}: {ax}"
    let mut search := "-"
    if units.toNat! ≤ 500 then
      let e ← elab' s!"decide (seek? sides work {request} = some (.found {side} {numbers} (work - {units})))" (mkConst ``Bool)
      let t2 ← IO.monoNanosNow
      let r ← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} e)
      let t3 ← IO.monoNanosNow
      unless r.isConstOf ``Bool.true do throwError "{name} at {v}: another reply in the kernel"
      search := toString ((t3 - t2) / 1000)
    IO.println s!"{name}\t{v}\t{(t1 - t0) / 1000}\t{value.sizeWithoutSharing}\t{← value.numObjs}\t{units}\t{search}"
    k := k + 1

elab "replay_all" : command => do
  let some file ← IO.getEnv "M21_FILE" | throwError "M21_FILE"
  liftTermElabM <| replay file

set_option maxHeartbeats 0 in
replay_all

end M21Replay
