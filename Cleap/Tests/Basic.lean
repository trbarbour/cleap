import Cleap.Meta.Surface
import Cleap.Std.Prod

/-!
# Cleap.Tests.Basic: test types and the enumerator of answers (TASK-3y, "Observing answers")

Until step 3i connects generated code to `KicsLean`'s search, tests observe answers through the
small enumerator below. It is not generated code. It is structural and fuel-bounded, and it
enumerates call-time choice: it walks a lifted term, chooses a branch at each choice ID, takes
the same branch at every occurrence of that ID, and returns the multiset of ground results.
Holes, guards and cuts are out of its scope and show up as `none`.
-/

namespace Cleap.Tests

/-- Peano numbers, as in the experiments: numbers and literals are out of scope (D9). -/
inductive N where
  | zero
  | succ (n : N)
  deriving DecidableEq, Repr, Lifted

/-- `failed` needs `Nonempty` (TASK-3y Y1). -/
instance : Nonempty N := ⟨.zero⟩

/-- Numerals for the tests. -/
def n : Nat → N
  | 0 => .zero
  | k + 1 => .succ (n k)

end Cleap.Tests

-- `Prod` is lifted by its owner, `Cleap.Std.Prod` (step P2.1).
deriving instance Lifted for Bool, List, Option

namespace Cleap.Tests

/-- Decisions taken so far: a branch for each choice ID met. -/
abbrev Choices := List (KicsLean.ID × Nat)

/-- The branch decided for `i`, if any. -/
def Choices.find (cs : Choices) (i : KicsLean.ID) : Option Nat :=
  (cs.find? (·.1 == i)).map (·.2)

/-- The outcome of walking a lifted term under some decisions. -/
inductive Step (β : Type) where
  /-- A ground value. -/
  | done (b : β)
  /-- A `fail` node: no answer on this path. -/
  | failed
  /-- An undecided choice with `n` branches. -/
  | need (i : KicsLean.ID) (n : Nat)
  /-- A hole, a guard or a cut: outside the enumerator's scope. -/
  | stuck

/-- Sequencing of steps. -/
def Step.bind {β γ : Type} (s : Step β) (f : β → Step γ) : Step γ :=
  match s with
  | .done b => f b
  | .failed => .failed
  | .need i n => .need i n
  | .stuck => .stuck

/-- Walking a lifted term of type `α`, with ground results in `β`. -/
class Collapse (α : Type) (β : outParam Type) where
  run : Choices → α → Step β

/-- `N.L`. -/
def runN (cs : Choices) : N.L → Step N
  | .zero => .done .zero
  | .succ m => (runN cs m).bind fun v => .done (.succ v)
  | .choice i ars alts => match cs.find i with
    | some k => runN cs (alts k)
    | none => .need i ars.length
  | .fail => .failed
  | _ => .stuck

instance : Collapse N.L N := ⟨runN⟩

/-- `Bool.L`. -/
def runB (cs : Choices) : Bool.L → Step Bool
  | .false => .done false
  | .true => .done true
  | .choice i ars alts => match cs.find i with
    | some k => runB cs (alts k)
    | none => .need i ars.length
  | .fail => .failed
  | _ => .stuck

instance : Collapse Bool.L Bool := ⟨runB⟩

/-- `Prod.L`. -/
def runP {α β α' β' : Type} [Collapse α α'] [Collapse β β'] (cs : Choices) : Prod.L α β → Step (α' × β')
  | .mk a b => (Collapse.run cs a).bind fun a' => (Collapse.run cs b).bind fun b' => .done (a', b')
  | .choice i ars alts => match cs.find i with
    | some k => runP cs (alts k)
    | none => .need i ars.length
  | .fail => .failed
  | _ => .stuck

instance {α β α' β' : Type} [Collapse α α'] [Collapse β β'] : Collapse (Prod.L α β) (α' × β') := ⟨runP⟩

/-- `List.L`. -/
def runL {α α' : Type} [Collapse α α'] (cs : Choices) : List.L α → Step (List α')
  | .nil => .done []
  | .cons a t => (Collapse.run cs a).bind fun a' => (runL cs t).bind fun t' => .done (a' :: t')
  | .choice i ars alts => match cs.find i with
    | some k => runL cs (alts k)
    | none => .need i ars.length
  | .fail => .failed
  | _ => .stuck

instance {α α' : Type} [Collapse α α'] : Collapse (List.L α) (List α') := ⟨runL⟩

/-- All answers of `t` under call-time choice, exploring at most `fuel` decisions per path.
`none` marks a path that met a hole, guard or cut, or ran out of fuel. -/
def answers {α β : Type} [Collapse α β] (fuel : Nat) (t : α) : List (Option β) :=
  go fuel []
where
  go : Nat → Choices → List (Option β)
    | 0, _ => [none]
    | f + 1, cs => match Collapse.run cs t with
      | .done b => [some b]
      | .failed => []
      | .stuck => [none]
      | .need i k => (List.range k).flatMap fun j => go f ((i, j) :: cs)

/-- The answers of `t` with enough fuel for the tests, as a multiset compared with `expected`. -/
def answersAre {α β : Type} [Collapse α β] [BEq β] (t : α) (expected : List β) : Bool :=
  (answers 32 t).isPerm (expected.map some)

end Cleap.Tests

namespace Cleap.Tests

open Lean Elab Command in
/-- `#logic_source f` prints what the lifter reads for the logic definition `f`: the
pre-definition of its skeleton, or its value (Q16). -/
elab "#logic_source " id:ident : command => do
  let src ← Cleap.Meta.resolveLogicName id
  let env ← getEnv
  let v ← match Structural.eqnInfoExt.find? env src with
    | some info => pure info.value
    | none => match env.find? src |>.bind (·.value?) with
      | some v => pure v
      | none => throwError "no value for {src}"
  logInfo m!"{src} :=\n{v}"

end Cleap.Tests
