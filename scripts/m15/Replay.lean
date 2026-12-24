import Measure

/-!
# Every exclusion as a theorem, checked by the kernel (step M15, M15.3)

`replay.sh DIR` runs this file on the systems of DIR and the certificates of `residual.tsv` and `supplied.tsv`. For each it adds the theorem
`¬ Derives .nil (query n s) (.ofNat v)`, whose proof is `valueSumOk_excl` with the multipliers and `rfl`: the kernel builds the rows from the
term again. A certificate that doesn't check is an error, and so is an axiom other than `propext` and `Quot.sound`. It prints the
milliseconds of the kernel, the nodes of the proof, and the largest multiplier.
-/

open Lean Meta Elab Command
open Cleap.Bridge.M15Sum

namespace M15Replay

/-- The systems by name, as text: how many unknowns, and the guards. -/
def systemsOf (dir : System.FilePath) : IO (Std.HashMap String (String × String)) := do
  let mut m := {}
  for entry in ← dir.readDir do
    unless entry.fileName.endsWith ".part" do continue
    for line in ← IO.FS.lines entry.path do
      match (line.splitOn "\t") with
      | f@(name :: _ :: n :: _) => if name != "#" then m := m.insert name (n, f.getLast!)
      | _ => pure ()
  return m

def parse (text : String) : TermElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `term text with
  | .ok s => return s
  | .error e => throwError e

def replay (dir : System.FilePath) (files : List System.FilePath) : TermElabM Unit := do
  let systems ← systemsOf dir
  let mut k := 0
  for file in files do
    for line in ← IO.FS.lines file do
      let [name, v, "sum", ls] := line.splitOn "\t" | continue
      let some (n, s) := systems[name]? | throwError "no system {name}"
      let request := s!".nil (query {n} {s}) (.ofNat {v})"
      let elab' (text : String) (type : Expr) : TermElabM Expr := do
        let e ← Term.elabTermEnsuringType (← parse text) type
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      let type ← elab' s!"¬ Cleap.Source.Derives {request}" (mkSort .zero)
      let ok ← elab' s!"valueSumOk {request} {ls} = true" (mkSort .zero)
      let multipliers ← elab' ls (mkApp (mkConst ``List [.zero]) (mkConst ``Int))
      let total ← elab' s!"(Cleap.Source.Total.ofNat {v} : Cleap.Source.Total (.ofNat {v}))" (← mkFreshExprMVar none)
      let rfl' := mkExpectedPropHint (← mkEqRefl (mkConst ``true)) ok
      let value ← mkAppOptM ``valueSumOk_excl #[none, none, none, none, none, some multipliers, some rfl', some total]
      let thm := Name.mkSimple s!"exclusion{k}"
      let t0 ← IO.monoNanosNow
      -- the kernel, in this thread: an error is thrown here
      let env ← ofExceptKernelException <| (← getEnv).addDeclCore 0 0 (.thmDecl { name := thm, levelParams := [], type, value }) none
      let t1 ← IO.monoNanosNow
      setEnv env
      for ax in ← collectAxioms thm do
        unless [``propext, ``Quot.sound].contains ax do throwError "{name} at {v}: {ax}"
      IO.println s!"{name}\t{v}\t{(t1 - t0) / 1000}\t{value.sizeWithoutSharing}\t{← value.numObjs}\t{ls}"
      k := k + 1

elab "replay_all" : command => do
  let some dir ← IO.getEnv "M15_DIR" | throwError "M15_DIR"
  let some files ← IO.getEnv "M15_FILES" | throwError "M15_FILES"
  liftTermElabM <| replay dir ((files.splitOn ":").map System.FilePath.mk)

set_option maxHeartbeats 0 in
replay_all

end M15Replay
