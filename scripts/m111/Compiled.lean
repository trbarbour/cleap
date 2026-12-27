import Cleap.Bridge.M111Share

/-!
# The same ways, compiled (step M111, private to this directory)

One line for each way and size: the microseconds, the median of 51 runs, in turn with the other ways. The first round doesn't count.
`m111 WAY N` calls one way once, for `calls.py`, which counts its calls.
-/

open Cleap.Bridge.M111Share

def main (args : List String) : IO Unit := do
  if let [name, n] := args then
    let some f := ways.lookup name | throw (IO.userError "no such way")
    IO.println (f n.toNat!)
    return
  for n in [10000, 20000] do
    let mut times : Array (Array Nat) := Array.replicate ways.length #[]
    for round in [0:52] do
      for (name, f) in ways, i in [0:ways.length] do
        let t0 ← IO.monoNanosNow
        let v ← (pure (f n) : IO Nat)
        if v != n then throw (IO.userError s!"{name}: {v}")
        let t1 ← IO.monoNanosNow
        if round != 0 then times := times.modify i (·.push ((t1 - t0) / 1000))
    for (name, _) in ways, ts in times do
      IO.println s!"compiled\t{name}\t{n}\t{(ts.qsort (· < ·))[25]!}"
