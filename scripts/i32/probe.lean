import Lean.Elab.Command

/-!
Step I32 (doc/TASK-LEAN-AFTER-526.md): under which setting of `backward.match.sparseCases` this file is compiled, and what the
setting does to a match written here. It needs nothing but Lean, so `probe.py` can put it into any project and start it in any way.

The setting is read twice: as the option's value (`option`), and from what Lean makes of a match with an alternative for the
rest (`shape.*`). The two must agree. A line is `PROBE <tab> what <tab> value`, on standard output.

`main` does nothing. It lets the file be started by `lean --run`, and stand for the root of a program.
-/

open Lean Elab Command

namespace I32Probe

inductive T where
  | leaf
  | num (n : Nat)
  | node (a b : T)
  | mark (t : T)

/-- A match with an alternative for the rest. -/
def rest : T → Nat | .leaf => 1 | .mark _ => 2 | _ => 0

/-- The same function, every constructor named. -/
def every : T → Nat | .leaf => 1 | .mark _ => 2 | .num _ => 0 | .node _ _ => 0

/-- As `rest`, on an option: one constructor is left. -/
def two : Option Nat → Nat | some n => n | _ => 0

/-- A table by numbers, as the lifter writes one for the sites of a program. -/
def table : Nat → Bool | 0 => true | 1 => false | 5 => true | _ => false

/-- A table by numbers in unary form. -/
def unary : Nat → Bool | .zero => true | .succ _ => false

/-- A table by paths, as the lifter's `ctxR`. -/
def paths : List Nat → Bool | [0] => true | [1] => false | 0 :: _ => true | _ => false

/-- Texts. -/
def text : String → Bool | "a" => true | "b" => false | _ => true

def subjects : List Name := [``rest, ``every, ``two, ``table, ``unary, ``paths, ``text]

/-- All constants that `n` rests on. -/
partial def closure (env : Environment) (seen : NameSet) (n : Name) : NameSet :=
  if seen.contains n then seen else
    match env.find? n with
    | none => seen
    | some info => info.getUsedConstantsAsSet.toArray.foldl (closure env) (seen.insert n)

def isSparse (n : Name) : Bool :=
  match n with | .str _ s => s.startsWith "_sparseCasesOn" | _ => false

/-- `sparse` or `full`, and the axioms. -/
def shape (env : Environment) (n : Name) : String :=
  let all := (closure env {} n).toArray
  let axioms := all.filter fun c => env.find? c matches some (.axiomInfo _)
  let form := if all.any isSparse then "sparse" else "full"
  s!"{form}, axioms {(axioms.qsort Name.lt).toList}"

def report (say : String → String → IO Unit) (opts : Options) (env : Environment) (ns : List Name) : IO Unit := do
  let some decl := (← getOptionDecls).find? `backward.match.sparseCases | throw <| .userError "no such option"
  let value := opts.get `backward.match.sparseCases (decl.defValue matches .ofBool true)
  say "option" s!"{value}{if opts.contains `backward.match.sparseCases then "" else ", Lean's default"}"
  for n in ns do say s!"shape.{n.getString!}" (shape env n)

run_cmd do
  let lines ← IO.mkRef #[]
  report (fun a b => lines.modify (·.push s!"PROBE\t{a}\t{b}")) (← getOptions) (← getEnv) subjects
  logInfo (.ofFormat (.text ("\n" ++ "\n".intercalate (← lines.get).toList ++ "\n")))

end I32Probe

def main : IO Unit := pure ()
