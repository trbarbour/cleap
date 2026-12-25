import Cleap.Bridge.V35Reads

/-!
# Cleap.Bridge.V35Record: the matrix of step V35, from a module with nothing else in it

doc/TASK-LEAN-AFTER-526.md, V35. Test module. The rows are pinned once, here. Every other scope, import order and retry
has to give these rows again (`agrees`).

A row: the case; the statement; the sites; the class's own decision; the unit's text; production's answer, by the read
that stops it.
-/

namespace Cleap.Bridge.V35Record

open Lean Meta
open Cleap.Bridge.V35Reads

/-- The matrix. -/
def recorded : String := "default
  List.filter | made | 0 1r 2r | fits | same | accepted
  honest | made | 0 1r 2r | fits | same | accepted
  named | made | 0 1r 2r | fits | same | accepted
  wrong theorem | made | 0 1r 2r | fits | same | theorem
  duplicated arm | made | 0 1r 2r | reading | text | reading
  quiet call | made | 0 0 1r 2r | reading | text | reading
  choice run twice | made | 0 1r 2r | reading | text | reading
all
  List.filter | made | 0 1r 2r | fits | same | accepted
  honest | made | 0 1r 2r | fits | same | accepted
  named | made | 0 1r 2r | fits | same | accepted
  wrong theorem | made | 0 1r 2r | fits | same | theorem
  duplicated arm | made | 0 1r 2r | reading | text | reading
  quiet call | made | 0 0 1r 2r | reading | text | reading
  choice run twice | made | 0 1r 2r | reading | text | reading
implicit
  List.filter | made | 0 1r 2r | fits | same | lemma
  honest | made | 0 1r 2r | fits | same | lemma
  named | made | 0 1r 2r | types | same | types
  wrong theorem | made | 0 1r 2r | fits | same | lemma
  duplicated arm | made | 0 1r 2r | reading | text | reading
  quiet call | made | 0 0 1r 2r | types | text | types
  choice run twice | made | 0 1r 2r | reading | text | reading
instances
  List.filter | made | 0 1r 2r | fits | same | lemma
  honest | made | 0 1r 2r | fits | same | lemma
  named | made | 0 1r 2r | types | same | types
  wrong theorem | made | 0 1r 2r | fits | same | lemma
  duplicated arm | made | 0 1r 2r | reading | text | reading
  quiet call | made | 0 0 1r 2r | types | text | types
  choice run twice | made | 0 1r 2r | reading | text | reading
reducible
  List.filter | made | ? ?r ?r | fits | same | lemma
  honest | made | ? ?r ?r | fits | same | lemma
  named | made | ? ?r ?r | types | same | types
  wrong theorem | made | ? ?r ?r | fits | same | lemma
  duplicated arm | made | ? ?r ?r | reading | text | reading
  quiet call | made | ? ? ?r ?r | types | text | types
  choice run twice | made | ? ?r ?r | reading | text | reading
none
  List.filter | made | ? ?r ?r | types | same | types
  honest | made | ? ?r ?r | types | same | types
  named | made | ? ?r ?r | types | same | types
  wrong theorem | made | ? ?r ?r | types | same | types
  duplicated arm | made | ? ?r ?r | types | text | types
  quiet call | made | ? ? ?r ?r | types | text | types
  choice run twice | made | ? ?r ?r | types | text | types"

#eval show MetaM Unit from do
  if (← shadowed) || (← otherInstance) then throwError "the scope isn't clean"
  let m := shown (← matrix)
  unless m == recorded do throwError "other rows:\n{m}"

/-- **Whether a scope gives the recorded rows.** `names` and `inst` say whether the scope hides the units' names and has
another instance for lists, and it is an error if it doesn't. -/
def agrees (names inst : Bool) : MetaM Unit := do
  unless (← shadowed) == names do throwError "whether names are hidden isn't as said"
  unless (← otherInstance) == inst do throwError "whether another instance is found isn't as said"
  let m := shown (← matrix)
  unless m == recorded do throwError "other rows:\n{m}"

end Cleap.Bridge.V35Record
