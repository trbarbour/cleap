import Cleap.Bridge.M112Store

/-! What the kernel is asked in step M112's measurement. Each is `true` for a case. The rows are literals. -/

open Cleap.Bridge.M23Round
open Cleap.Bridge.M112Store

namespace M112Asked

def rowsOf (gs : List (List Int × Int)) : List Cleap.Bridge.LeastPoint.Con := gs.map fun g => ⟨0, g.1, g.2⟩

/-- Step M23's check. -/
def list (n : Nat) (gs : List (List Int × Int)) (D : Derivation) : Bool := (check n (rowsOf gs) D).isNone
/-- The kernel makes the tree. -/
def tree (n : Nat) (gs : List (List Int × Int)) (D : Derivation) : Bool := (checkTree n (rowsOf gs) D).isNone
/-- The tree is in the evidence. -/
def given (n : Nat) (gs : List (List Int × Int)) (G : Given) : Bool := match checkGiven n (rowsOf gs) G with
  | some o => o.isNone
  | none => false
/-- The latest line first. -/
def near (n : Nat) (gs : List (List Int × Int)) (D : Derivation) : Bool := (checkNear n (rowsOf gs) D).isNone

/-- What `given` says of a derivation is what the plain check says of its list. -/
theorem given_list {n : Nat} {gs : List (List Int × Int)} {G : Given} (h : given n gs G = true) : list n gs G.plain = true := by
  unfold given at h
  split at h
  · rename_i o ho; unfold list; rw [← checkGiven_eq ho]; exact h
  · cases h

end M112Asked
