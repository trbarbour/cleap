import Cleap.Bridge.REP126Parts
import Cleap.Bridge.REP152Faces
import Cleap.Bridge.REP175Lists

/-!
# Cleap.Bridge.REP186Faces: what a lesson about a table for seven fields says (step REP186)

doc/trace/REP186.md. The fields have the names 0 to 6, along the pairs of the table (step REP126).
-/

namespace Cleap.Trace.Obs.FieldsEnv.Seven

/-- **A lesson**: a table that lacks these lists hasn't all of these words. -/
structure Lesson where
  /-- The absent lists that are known, four at most. If the lesson is `alone`, only those without the field `gap`. -/
  absent : List Nat
  /-- The field without a face. Each list that isn't known has all other fields. With 7 there is no such field. -/
  gap : Nat
  /-- How many of the lists that aren't known lack the field `gap`. -/
  count : Nat
  /-- With 1 the lesson says nothing of the lists that have the field `gap`. -/
  alone : Nat
  /-- If not empty, the letters that these `count` lists have at `place`. -/
  letters : List Nat
  place : Nat
  /-- The known words of each face: numbers of words over six fields, in the names of the face. -/
  known : List (List Nat)
  /-- The search that ends. -/
  cert : List Nat

end Cleap.Trace.Obs.FieldsEnv.Seven
