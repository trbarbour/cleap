import Lean
import NatFixtures.Clients

/-!
# Is the equation a conversion for the kernel?

Asks the kernel, without the elaborator, whether `Eq.refl` proves the equation of `countdown` at a closed number, and
at an open one. `run.sh` compares the answers on each version with `conversion.tsv`. An open point is where 4.36.0
does more than the change: there a proof by `rfl` that relies on it would have to use the equation instead.
-/

open Lean Meta

def closed : Prop := (NatFixtures.countdown 3).1 = [2, 1, 0]
def open' : Prop := ∀ n : Nat, (NatFixtures.countdown (n + 1)).1 = n :: (NatFixtures.countdown n).1

#eval show MetaM Unit from do
  for (point, s) in [("closed", ``closed), ("open", ``open')] do
    let e ← withTransparency .all <| unfoldDefinition (.const s [])
    let v ← forallTelescope e fun xs b => do mkLambdaFVars xs (← mkEqRefl b.appFn!.appArg!)
    let r := (← getEnv).toKernelEnv.addDeclCore 0 0
      (.thmDecl { name := `x, levelParams := [], type := e, value := v }) none
    IO.println s!"{point}\t{if r matches .ok _ then "conversion" else "no"}"
