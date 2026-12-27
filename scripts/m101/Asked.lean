import Cleap.Bridge.M101Prune

/-! What the kernel is asked in step M101's measurement. Each is `true` for a case. The rows are literals. -/

open Cleap.Bridge.M23Round
open Cleap.Bridge.M101Prune (compact)

namespace M101Asked

def rowsOf (gs : List (List Int × Int)) : List Cleap.Bridge.LeastPoint.Con := gs.map fun g => ⟨0, g.1, g.2⟩

def checks (n : Nat) (gs : List (List Int × Int)) (D : Derivation) : Bool := (check n (rowsOf gs) D).isNone

/-- The kernel leaves the lines out itself, and checks what is left. -/
def compacts (n : Nat) (gs : List (List Int × Int)) (D : Derivation) : Bool := checks n gs (compact D)

end M101Asked
