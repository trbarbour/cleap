module
-- Step I15, T3: a constant of each kind, read by InModule.lean, WithAll.lean and Legacy.lean.
public def hidden (n : Nat) : Nat := n * 2
@[expose] public def shown (n : Nat) : Nat := n + 0
public theorem law : hidden 0 = 0 := by unfold hidden; rfl
public axiom assumed : hidden 1 = 3
private def helper : Nat := 1
public opaque «sealed» : Nat
public inductive T where | mk
