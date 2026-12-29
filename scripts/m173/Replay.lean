import Lean
import Measure

/-!
# The kernel on the derivations of step M173

`M173=FILE lake lean Replay.lean` reads one of the files that `candidates.py DIR` writes, works out `tidy` and `sum` for each request there, and gives the kernel, for each derivation, the theorem `check n rows D = none` with the proof `rfl`.
It prints how many the kernel takes. The environment stays as it was. As a control each derivation is also tried on rows that 0 solves.
-/

open Lean
open Cleap.Bridge.M23Round (check Src Rule Line Derivation)
open Cleap.Bridge.M25Box (Row)
open Cleap.Bridge.M29Range (consOf)
open Cleap.Bridge

deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation

namespace M173Replay

/-- Whether the kernel takes `check n rows D = none` by `rfl`. -/
def accepts (env : Environment) (n : Nat) (rows : List Row) (D : Derivation) : Bool :=
  let said := mkApp3 (mkConst ``check) (toExpr n) (mkApp (mkConst ``consOf) (toExpr rows)) (toExpr D)
  let nothing := mkApp (mkConst ``Option.none [0]) (mkConst ``M23Round.Refused)
  let type := mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``Option [0]) (mkConst ``M23Round.Refused)) said nothing
  let value := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) (mkConst ``M23Round.Refused)) nothing
  (env.addDeclCore 0 0 (.thmDecl { name := `m173, levelParams := [], type, value }) none).toOption.isSome

/-- With `tidy` and then `sum`: requests, derivations, those that the kernel takes, and those that it takes for a request where the constant of every row is 0, which 0 solves. The last must be none. -/
def count (env : Environment) (rs : Array M173Measure.Request) (way : M173Measure.Request → M173Measure.Answer) : Nat × Nat × Nat × Nat := Id.run do
  let mut made := 0
  let mut good := 0
  let mut bad := 0
  for r in rs do
    if let .proof D := way r then
      made := made + 1
      if accepts env r.unknowns r.rows D then good := good + 1
      if accepts env r.unknowns (r.rows.map fun (cs, _) => (cs, 0)) D then bad := bad + 1
  return (rs.size, made, good, bad)

run_cmd do
  let some file ← IO.getEnv "M173" | throwError "M173 is not set"
  let rs ← (← IO.FS.lines file).mapM fun t => IO.ofExcept (M173Measure.readRequest t)
  for (name, way) in [("tidy", M173Measure.on .tidy 200), ("sum", M173Measure.sum)] do
    logInfo m!"{name}: requests, derivations, taken by the kernel, taken for rows that 0 solves: {count (← getEnv) rs way}"

end M173Replay
