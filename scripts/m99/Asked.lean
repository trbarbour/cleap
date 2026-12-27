import Cleap.Bridge.M99Keep

/-! What the kernel is asked in step M99's measurement. Each is `true` for a case. The rows are literals. -/

open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Derivation check)
open Cleap.Bridge.M99Keep (fits)

namespace M99Asked

abbrev Rows : Type := List (List Int × Int)

def cons (gs : Rows) : List Con := gs.map fun g => ⟨0, g.1, g.2⟩

/-- A derivation, checked on the new rows. -/
def checks (n : Nat) (gs : Rows) (D : Derivation) : Bool := (check n (cons gs) D).isNone

/-- The map, compared with the new rows. With the old check, which is a theorem already, that is all (`keeps`). -/
def mapped (m : List Nat) (rows gs : Rows) : Bool := fits m (cons rows) (cons gs)

end M99Asked
