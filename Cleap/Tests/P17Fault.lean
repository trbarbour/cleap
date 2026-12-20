import Cleap.Tests.Sharing

/-!
# Cleap.Tests.P17Fault: generator faults in the key proofs (steps P17 T3, P18 T1)

doc/TASK-P17.md S2, T3. Fixture: out of every production module, because the coverage check
fails on a program without keys by a generator fault anywhere else (a fault is a bug, not a fact to
pin; Fable's ruling on P17). A kernel failure injected into a plain function's key attempt (label
`f.keys`) is recorded as a generator fault, with a message other than the resource limit's
(`Cleap.Bridge.P17Tests.lim`) and the fixed-parameter limit's. A kernel failure injected into a
group's captured attempt (step P17.2, label `u.keysCaptured`) leaves nothing, is recorded as a
generator fault, not as the fallback's ordinary reason (Codex on PR 252), and the attempt run again
under the same names succeeds (the retry of step E9).
-/

namespace Cleap.Tests.P17Fault

open Lean Elab Command Cleap.Meta
open Cleap.Tests.Sharing
open Cleap.Std (N)

set_option cleap.test.injectFailureAt "Cleap.Tests.P17Fault.flt.keys" in
/-- The key proof's attempt with an injected kernel failure. -/
@[logic] def flt (x : N) : N := add x x

run_cmd do
  let env ← getEnv
  let some why := keysReasonOf env ``flt.L | throwError "T3: flt has keys"
  unless why.gap == .missing && why matches .fault .injected _ do throwError "T3: flt {repr why}"

set_option cleap.test.injectFailureAt "Cleap.Tests.P17Fault.rfInj.keysCaptured" in
/-- A group whose function parameter is used after a sharing step (as `P17Tests.rf`), with a failure
injected into its captured attempt. -/
@[logic] def rfInj (f : N → N) : N → N
  | .zero => .zero
  | .succ k => let y : N := atom!(1 ≤ k) &> k; f (add y y)

run_cmd do
  let env ← getEnv
  let u := `Cleap.Tests.P17Fault.rfInj
  if env.contains (u ++ `G_keys_all) || env.contains (u ++ `L ++ `keys) ||
      (keysExt.getState env).contains (u ++ `L) then
    throwError "retry: the injected captured attempt left a declaration"
  let some why := keysReasonOf env (u ++ `L) | throwError "retry: no record"
  unless why matches .fault .injected _ do throwError "retry: the fault was recorded as {repr why}"
  -- Run again under the same names, without injection: it succeeds (and is discarded).
  withoutModifyingEnv do
    emitKeys #[u] none #[u ++ `L]
    let env ← getEnv
    unless env.contains (u ++ `L ++ `keys) &&
        ((keysFormExt.getState env).find? (u ++ `L)).any (·.succeeded == some .captured) do
      throwError "retry: the captured attempt failed under the same names"

/-! ## Step P18 (T1): an unexpected fault, by the checkpoint inside the attempt

`cleap.test.injectAt "keys"` injects a kernel failure at the key emitters' checkpoint (after their
first theorem): an exception inside the attempt's own work, untagged, so a generator fault of the
kind `unexpected` (closed world, Fable's ruling D2.4); `flt` above is the kind `injected` (the
failure injected after the attempt completed, at its label). -/

set_option cleap.test.injectAt "keys" in
/-- A plain function whose key attempt fails at the checkpoint. -/
@[logic] def unx (x : N) : N := add x x

run_cmd do
  let env ← getEnv
  let some why := keysReasonOf env ``unx.L | throwError "P18 T1: unx has keys"
  unless why matches .fault .unexpected _ do throwError "P18 T1: unx {repr why}"
  let some r := keysRecordOf env ``unx.L | throwError "P18 T1: no record"
  unless r.attempts.size == 1 && r.succeeded.isNone do throwError "P18 T1: unx {repr r}"

end Cleap.Tests.P17Fault
