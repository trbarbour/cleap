import Cleap.Category
library_module generator

/-!
# Cleap.Meta.ChoiceScope: a choice whose guards hold for one alternative only (step LU5)

doc/reports/REPORT-LU5.md. `g &> x <|> y` means `(g &> x) <|> y`, since `<|>` binds more loosely than `&>`. Step LU3 wrote it by mistake and got a plan that breaks `g`.

`boundaries` finds these places in the text of a definition, where the brackets are still there. It is a function of the syntax and changes nothing. `Cleap.Meta.Surface` makes the linter `linter.cleap.choiceScope` of it (Tim's choice, 27 December 2026), and passes the kind of `g &> x`, which is declared there.

* A **row** is `x₁ <|> x₂ <|> … <|> xₙ` without brackets around a part of it. One place is reported for each row: the first `<|>` whose left side is an unbracketed `… &> x`.
* Brackets of either kind settle it: `g &> (x <|> y)` and `(g &> x) <|> y` aren't reported.
-/

namespace Cleap.Meta.ChoiceScope

open Lean

/-- A place where guards end at a choice. -/
structure Boundary where
  /-- The `<|>`. -/
  token : Syntax
  /-- The guards that hold on its left only, in their order. There is at least one. -/
  guards : List Syntax

/-- The sides of `a <|> b`, and its token. -/
def choice? (s : Syntax) : Option (Syntax × Syntax × Syntax) :=
  if s.isOfKind `«term_<|>_» then some (s[0], s[1], s[2]) else none

/-- The guard and the rest of `g &> x`, whose kind is `guard`. -/
def guarded? (guard : SyntaxNodeKind) (s : Syntax) : Option (Syntax × Syntax) :=
  if s.isOfKind guard then some (s[0], s[2]) else none

/-- The nodes of a text, each before its parts. -/
def nodes (s : Syntax) : List Syntax := Id.run do
  let mut out := #[]
  for x in s.topDown (firstChoiceOnly := true) do out := out.push x
  return out.toList

/-- The guards of `g₁ &> … &> gₙ &> x`, none if there is no guard. **What follows a guard starts where the next one would**, so one pass over the nodes is enough: brackets start before what is in them. -/
def guards (guard : SyntaxNodeKind) (s : Syntax) : List Syntax :=
  ((nodes s).foldl (init := (s.getPos?, ([] : List Syntax))) fun (next, gs) x => match guarded? guard x with
    | some (g, rest) => if next.isSome && x.getPos? == next then (rest.getPos?, g :: gs) else (next, gs)
    | none => (next, gs)).2.reverse

/-- **The places in a text**, one at most for each row. `settled` has the starts of the right sides whose row was reported already. -/
def boundaries (guard : SyntaxNodeKind) (s : Syntax) : List Boundary :=
  ((nodes s).foldl (init := (([] : List String.Pos.Raw), ([] : List Boundary))) fun (settled, found) x => match choice? x with
    | none => (settled, found)
    | some (left, token, right) =>
      let before := x.getPos?.any settled.contains
      let gs := guards guard left
      let settled := if before || !gs.isEmpty then right.getPos?.toList ++ settled else settled
      (settled, if before || gs.isEmpty then found else ⟨token, gs⟩ :: found)).2.reverse

/-! ## The message -/

/-- A text as it was written, with one space for each gap or comment. -/
def written (s : Syntax) : String :=
  (nodes s).foldl (init := "") (fun out x => match x with
    | .atom i v => out ++ v ++ gap i
    | .ident i v .. => out ++ v.toString ++ gap i
    | _ => out) |>.trimAscii.toString
where
  gap : SourceInfo → String
    | .original _ _ trailing _ => if trailing.isEmpty then "" else " "
    | _ => " "

/-- Up to four guards, or the first two and the last one. -/
def listed (gs : List String) : String :=
  let quoted := gs.map fun g => s!"`{g}`"
  match quoted.splitAt 2, quoted.getLast? with
  | (start, rest), some last => if rest.length ≤ 2 then ", ".intercalate quoted else s!"{", ".intercalate start}, … ({rest.length - 1} more), {last}"
  | _, none => ""

def Boundary.text (b : Boundary) : String :=
  let (these, it) := if b.guards.length = 1 then ("this guard holds", "it is") else ("these guards hold", "one of them is")
  s!"{these} only for the alternative on the left of this `<|>`: {listed (b.guards.map written)}\n\
  `<|>` binds more loosely than `&>`, so `g &> x <|> y` means `(g &> x) <|> y`.\n\
  • If {it} meant for the other alternatives too, open a bracket after it, and give an alternative with guards of its own brackets too: `g &> ((h &> x) <|> y)`.\n\
  • If not, write brackets around each guarded alternative: `(g &> x) <|> y`.\n\
  Either way this message goes away."

end Cleap.Meta.ChoiceScope
