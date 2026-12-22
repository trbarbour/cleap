import Lean.Message
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.G12Reason: why a query has no readable graph (step G12, acceptance criterion 1)

Metaprogram module. The readers of `Cleap.Bridge.GraphGen` return `Except Refusal _`, so every refusal of
`q.graph_iff` is one of the reasons listed here, by type: a new reason is a new constructor. A refusal
says that no readable graph is generated and nothing about the results (Y4 of doc/TASK-G12.md): a query
**without results** is a claim, `… ↔ False` (`IffForm.empty`).
-/

namespace Cleap.Bridge.GraphGen

open Lean

/-- **The reasons for which no readable graph is generated.** -/
inductive Refusal where
  /-- A walk ran out of fuel at this part of the body (E10's rule: no walk passes by exhaustion). -/
  | tooDeep (part : String)
  /-- This part of the body is not a constructor of the source language. -/
  | notSource (part : String)
  | guardBinds (input : Bool)
  | fieldOfOther
  | fieldOfNumber
  | guardNotAtom (constructor : String)
  | atomNotLiteral
  | atomNotNumber
  | variableOutside
  | projectionOfNumber
  | successorOfPair
  | lateBinding
  | otherRecursion
  | additionUndefined
  | additionOfOther
  /-- The result is this constructor: a call, a choice or a case where none is read. -/
  | resultNotBuilt (constructor : String)
  | readsFailed
  | twoUnknowns
  | unknownAfter
  | bindingNotValue (why : Refusal)
  | unknownType
  | alternativeNotNumber
  | alternativeShape
  | caseNotValue (why : Refusal)
  | caseOnPair
  | choiceNames
  /-- A broken invariant of the generator, not a property of the query. -/
  | internal (msg : String)
  deriving Inhabited, Repr

/-- The reason, as a report words it. -/
def Refusal.text : Refusal → String
  | .tooDeep p => s!"{p} too deep to read"
  | .notSource p => s!"{p} that is not a source constructor"
  | .guardBinds input => "a guard that binds something other than a field" ++
      if input then " of an input" else ""
  | .fieldOfOther => "a field of something other than an input"
  | .fieldOfNumber => "a field of an input that is not a pair"
  | .guardNotAtom k => s!"a guard that is not an atom (`{k}`)"
  | .atomNotLiteral => "an atom whose terms are not literal"
  | .atomNotNumber => "an atom over something other than a number of the input"
  | .variableOutside => "a result variable outside the inputs"
  | .projectionOfNumber => "a projection of a number"
  | .successorOfPair => "a successor of a pair"
  | .lateBinding => "a local binding or a private unknown before the result"
  | .otherRecursion => "a recursion other than addition (`recNat` whose step is not the successor \
      of the recursive result)"
  | .additionUndefined => "an addition of a number that is not defined"
  | .additionOfOther => "an addition of something other than numbers"
  | .resultNotBuilt k => s!"a result that is not built from the inputs (`{k}`)"
  | .readsFailed => "a read of a `failed` binding"
  | .twoUnknowns => "two private unknowns (out of scope: one at most)"
  | .unknownAfter => "a private unknown after a guard or a local binding"
  | .bindingNotValue w => s!"a local binding of something that is not a value of the inputs ({w.text})"
  | .unknownType => "a private unknown that is neither a number nor a pair of numbers (out of scope)"
  | .alternativeNotNumber => "a shared choice whose alternatives are not numbers of the inputs \
      (step G10.2)"
  | .alternativeShape => "a shared choice whose alternatives are not `succ^k 0` or `succ^k y` \
      (step G10.2)"
  | .caseNotValue w => s!"a case on something that is not a value of the inputs ({w.text})"
  | .caseOnPair => "a case on a pair"
  | .choiceNames => "a shared choice among several private binders, on the number route"
  | .internal m => s!"internal: {m}"

instance : ToString Refusal := ⟨Refusal.text⟩

instance : ToMessageData Refusal := ⟨fun r => m!"{r.text}"⟩

end Cleap.Bridge.GraphGen
