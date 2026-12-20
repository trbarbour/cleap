import Cleap
import Cleap.Tests.Basic
import Cleap.Tests.Constraints
import KicsLean.Derive
import KicsLean.RefSolver
open Cleap.Std (N)

/-!
# Discovery evidence, step S5.0: the generator's gaps, and the two findings pinned

doc/TASK-S5.md S5.0, with Fable's ruling (REPORT-S5 A11).

* **A section variable named like a generated declaration** (`q.R` under `variable {R : …}`) made
  the bundle fail to elaborate, so the query had no `iterates`. `atRoot` now clears section
  variables (`RClash.q5`). This is why `call5` had no `call5.R` (`Cleap/Bridge/LetFuelCall.lean`
  declares `variable {R : List (List Nat)}`).
* **Typing and the bound for definitions with parameters** (`Cleap/Meta/ParamEvidence.lean`):
  `f.L.typed` and `f.L.aw`, so a query calling `dbl` or `small` is typed and bounded
  (`call5` in `Cleap/Bridge/S5Call5.lean`; `small`, `predQ` here). A pair-valued result has
  no typing (`dup`), with its reason.
* **V1** (`predQ_run`): a generated query posts an atom on a field (`arg 0 x`, the predecessor
  of the free `x`), the search accepts it (no refusal), the run is exhaustive, the constrained
  answer witnessed; that post fails the root-only test (`rootOK`), so S4's `RootRefs` is false
  for `predQ`.
* **C4's term** (`c4`): a choice lifted out of an atom's operand posts two payloads under one
  key, so `KeysOK` over all guards is false (`c4_not_keysOK`).
-/

namespace Cleap.Tests.S5Evidence

set_option synthInstance.maxSize 1024

open Cleap.Tests
open KicsLean

namespace RClash

variable {R : Nat}

/-- A query under a section variable named `R`. -/
@[logic] def q5 : N := let b : N := free; Cleap.Tests.Constraints.add b b

example : Refining Cleap.Std.N.L := q5.R

end RClash

/-! ## Definitions with parameters -/

@[logic] def small (n : N) : N := atom!(n ≤ 2) &> n
@[logic] def predQ : N := let x : N := free; match x with | .zero => N.zero | .succ p => small p

/-- info: small: typed: small.L.typed; not conserving: not a query -/
#guard_msgs in #logic_typing small
/-- info: small: bounded: small.L.aw -/
#guard_msgs in #logic_alts small
/-- info: predQ: typed: predQ.typed; conserving: predQ.wellTyped_iff_raw -/
#guard_msgs in #logic_typing predQ
/-- info: predQ: bounded: predQ.alts -/
#guard_msgs in #logic_alts predQ

example : ∀ n, BBranching predQ.ctx (predQ.L n Supply.root) 2 := predQ.bbranching

/-- A pair-valued result: typed since step P11 (the typing walk accepts a pair result of a
function; before, "result type `Prod.L …` has no typing lemmas"). -/
@[logic] def dup (a : N) : N × N := (a, a)

/-- info: dup: typed: dup.L.typed; not conserving: not a query -/
#guard_msgs in #logic_typing dup

/-! ## V1: a field post, accepted by the search, not root-only -/

/-- The view of a run pinned by V1. -/
def v1View (r : PSearchResult Cleap.Std.N.L) :
    Nat × Nat × Bool × List (List ID × Bool × Option (List Int)) :=
    (r.candidates.length, r.refused.length, r.exhaustive,
     r.candidates.map fun c => (c.answer.branch.log.cols,
       c.answer.branch.log.all fun e => e.2.rootOK predQ.ctx,
       match c.label with | .witnessed m => some m | .unresolved => none))

theorem predQ_run : v1View (searchP predQ.ctx (Linear.refSolver 4) 100 5 (predQ.L 6 Supply.root) 200) =
    (2, 0, true, [([], true, some []), ([.arg 0 (.prog [0])], false, some [0])]) := by
  decide +kernel

/-! ## C4's term: `KeysOK` false for generated code -/

@[logic] def c4 : N := let x : N := free; atom!((x <|> N.zero) ≤ 2) &> x

theorem c4_guards : KicsLean.N.L.guards (c4.L 0 Supply.root).toRef =
    [(.prog [2], ⟨[(.prog [0], 1)], -2, .le⟩), (.prog [2], ⟨[], -2, .le⟩)] := by
  decide +kernel

theorem c4_not_keysOK : KeysOK (KicsLean.N.L.guards (c4.L 0 Supply.root).toRef) = false := by
  decide +kernel

end Cleap.Tests.S5Evidence
