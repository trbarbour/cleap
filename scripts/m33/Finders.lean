import Request

/-!
# The finders and the orders that step M33 compares, with fixed limits

`limitsE`, `limitsB`: the limits that REPORT-M27 and REPORT-M30 advise, written out here so that a later change of a default changes nothing. The
command's checker has no limit of its own.
-/

open Cleap.Bridge
open Cleap.Bridge.NegTable (Inp)
open Cleap.Bridge.M23Round (Src Line Derivation)
open Cleap.Bridge.M33First

namespace M33

/-- 500 rows at one time, 500 combinations, numbers to 10⁹: for the guards, and again for the value's equation. -/
def limitsE : M14Find.Budget := ⟨500, 500, 10 ^ 9⟩

/-- 8 rounds, 1,000 steps of the simplex method, 60 facts. -/
def limitsB : M30Bound.Limits := ⟨8, 1000, 60⟩

inductive Way where
  /-- Today's command. -/
  | table
  /-- The elimination of step M27. -/
  | elim
  /-- The finder of step M30. -/
  | bound
  | elimBound
  | boundElim
  deriving DecidableEq, Repr

def Way.all : List Way := [.table, .elim, .bound, .elimBound, .boundElim]

def Way.name : Way → String
  | .table => "table" | .elim => "elim" | .bound => "bound" | .elimBound => "elim-bound" | .boundElim => "bound-elim"

def Way.ofName (s : String) : Option Way := Way.all.find? (·.name == s)

abbrev Case.Answered (c : Case) : Type := Reply (Inp.env c.input) c.body c.ask

def runE (c : Case) : c.Answered := elim limitsE _ _ _
def runB (c : Case) : c.Answered := bound limitsB _ _ _

def Way.run (w : Way) (c : Case) : c.Answered := match w with
  | .table => Cleap.Bridge.M33First.table c.checker c.tbl c.input c.body c.ask
  | .elim => runE c
  | .bound => runB c
  | .elimBound => inTurn [fun _ => runE c, fun _ => runB c]
  | .boundElim => inTurn [fun _ => runB c, fun _ => runE c]

/-! ## Evidence as text -/

def showSrc : Src → String
  | .row i => s!"r{i}"
  | .line i => s!"l{i}"
  | .unknown j => s!"u{j}"

def showLine (l : Line) : String :=
  let how := match l.how with
    | .sum ps => "+".intercalate (ps.map fun (p : Int × Src) => s!"{p.1}{showSrc p.2}")
    | .div d s => s!"/{d}{showSrc s}"
  s!"{how}={",".intercalate (l.says.1.map toString)}:{l.says.2}"

/-- The text of step M30, which `scripts/m26/join.py` reads. -/
def showDerivation (D : Derivation) : String := ";".intercalate (D.lines.map showLine ++ [s!"!{showSrc D.last}"])

def Miss.name : Miss → String
  | .table true => "no rule applies"
  | .table false => "no certificate"
  | .noSum => "no sum"
  | .elim .rows => "rows" | .elim .combos => "combinations" | .elim .size => "size"
  | .bound .closed => "no new fact"
  | .bound .rounds => "rounds" | .bound .pivots => "pivots" | .bound .facts => "facts" | .bound (.refused _) => "ERROR"
  | .unread => "unread"
  | .refused => "refused"
  | .partialInput => "undefined input"

/-- The answer, the kind of evidence, and the evidence, or the reasons of the misses. -/
def text {c : Case} : c.Answered → String × String × String
  | .no (.cert (.rule (.inl (.freeN _ ls)))) _ => ("no", "guards", toString ls)
  | .no (.cert (.rule r)) _ => ("no", s!"rule {Cleap.Bridge.ValRule.libXV.label (Cleap.Bridge.ValRule.libXV.root r)}", "-")
  | .no (.cert (.sum ls)) _ => ("no", "equation", toString ls)
  | .no (.cert (.guards D)) _ | .no (.cert (.value D)) _ | .no (.derivation D) _ => ("no", if D.lines.any (·.how matches .div ..) then "rounded" else "derivation", showDerivation D)
  | .yes us _ => ("yes", "point", toString us)
  | .result _ => ("yes", "result", "-")
  | .miss ws => ("open", ", ".intercalate (ws.map Miss.name), "-")

end M33
