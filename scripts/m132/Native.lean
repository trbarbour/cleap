import Cleap.Bridge.M132Fresh

/-!
Step M132: the same check twelve times under a limit that suffices for one, on the caller's thread and each on a thread of its own. `run.sh` runs this program interpreted and as machine code. It exits with 1 if a check on its own thread stops, or if the checks on one thread don't: then the limit shows nothing.
-/
open Lean
open Cleap.Bridge.M132Fresh

/-- `(List.range 50).length = 50`, by computation. -/
def decl : Declaration :=
  let n := mkRawNatLit 50
  let len := mkApp2 (mkConst ``List.length [0]) (mkConst ``Nat) (mkApp (mkConst ``List.range) n)
  .thmDecl { name := `again, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) len n, value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) n }

def count (check : BaseIO (Except Kernel.Exception Environment)) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  let mut ok := 0
  for _ in [0:12] do
    if (← check).isOk then ok := ok + 1
  return (ok, ((← IO.monoNanosNow) - start) / 12000)

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {}
  let (one, _) ← count (checkHere env 5000 5000 decl none)
  let (own, us) ← count (checkAnew env 5000 5000 decl none)
  let (free, usHere) ← count (checkHere env 0 5000 decl none)
  IO.println s!"again\t{" ".intercalate args}\ton one thread {one} of 12\teach on its own {own} of 12\t{us} µs each, without a limit on one thread {usHere} µs ({free} of 12)"
  return if own == 12 && one < 12 && free == 12 then 0 else 1
