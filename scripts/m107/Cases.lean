import Trial.Depth
import Trial.Narrow
import Trial.Now
import Trial.Numbers
import Trial.Place
import Trial.Reading
import Cleap.Bridge.M23Client
import Cleap.Bridge.M48Tests
import Cleap.Bridge.M98Client

/-!
# Step M107: requests with a public number of each size, given to the command and to its repaired copies

doc/TASK-LEAN-AFTER-928.md M107. `trial TAG ANS by W` runs the same request through each copy, prints a line for each, and puts the environment back. PROTOCOL.md says what is compared.
-/

open Lean Elab Command
open Cleap.Source (Total)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Client Cleap.Bridge.M23Round Cleap.Bridge.M98Client

namespace M107Cases

/-- What a client sees of one run: whether the theorem is there, and the first line of what the command says, but for a success. -/
def run (cmd : Syntax) (name : Name) : CommandElabM (Nat × Bool × String) := do
  let env ← getEnv
  let old := (← get).messages
  modify fun s => { s with messages := {} }
  let t ← IO.monoNanosNow
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) do elabCommand cmd
  let ns := (← IO.monoNanosNow) - t
  let there := (← getEnv).contains name
  let said ← (← get).messages.toList.filterMapM fun m => do
    if m.severity == .error then return some (← m.data.toString) else return none
  modify fun s => { s with messages := old }
  setEnv env
  let first := (("|".intercalate said).splitOn "\n").headD ""
  return (ns / 1000, there, first)

/-- `trial TAG ANS by W`: a line for each copy: the tag, the copy, microseconds, `yes` or `no`, and the error. The first run of a request isn't counted: it loads what the others then find. -/
elab "trial " tag:str ans:term:max " by " w:term:max : command => do
  let some nm ← liftTermElabM do
      let e ← Term.elabTerm ans none
      Term.synthesizeSyntheticMVarsNoPostponing
      let ty := (← Meta.inferType (← instantiateMVars e)).headBeta
      return match (ty.getAppArgs[4]!).getAppFn.constName? with | some (.str q "negQuery") => some (q ++ `m107) | _ => none
    | throwError "no query"
  let id := mkIdent `m107
  let now ← `(#confirm_now $ans by $w as $id)
  let copies : List (String × Syntax) := [("now", now), ("depth", ← `(#confirm_depth $ans by $w as $id)), ("reading", ← `(#confirm_reading $ans by $w as $id)),
    ("place", ← `(#confirm_place $ans by $w as $id)), ("numbers", ← `(#confirm_numbers $ans by $w as $id)),
    ("narrow", ← `(#confirm_narrow $ans by $w as $id))]
  discard <| run now nm
  let mut times : List (String × List Nat × Bool × String) := []
  for (name, cmd) in copies do
    let mut ts := []
    let mut last := (false, "")
    for _ in [0:3] do
      let (t, there, said) ← run cmd nm
      ts := t :: ts
      last := (there, said)
    times := times ++ [(name, ts.mergeSort, last)]
  let out ← IO.getStdout
  for (name, ts, there, said) in times do
    out.putStrLn s!"{tag.getString}\t{name}\t{ts[1]!}\t{ts[2]!}\t{if there then "yes" else "no"}\t{said}"
  out.flush

/-! ## Evidence -/

/-- For `boxes` where the public number divided by 2,000, upwards, is `c`: right for `c ≥ 1`. -/
def by_ (c : Int) : Derivation :=
  ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], c)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * c - 1999)⟩], .line 1⟩
/-- The second line is wrong, by 1. -/
def second (c : Int) : Derivation := { by_ c with lines := (by_ c).lines.set 1 ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * c - 1998)⟩ }
/-- Right lines, and an end that can hold. -/
def ending (c : Int) : Derivation := { by_ c with last := .line 0 }
/-- `n` copies of a guard, the last of them wrong. -/
def copies (n : Nat) (k : Int) : Derivation :=
  ⟨(List.range n).map fun i => ⟨.sum [(1, if i = 0 then .row 1 else .line (i - 1))], ([2000, 2000, -2000], if i + 1 = n then k + 1 else k)⟩, .line 0⟩

/-- The divided number at the public number `k`. -/
def part (k : Nat) : Nat := (k + 1999) / 2000

/-- `size K`: the requests with the public number `K`: right evidence, a wrong first line, a wrong second line, a wrong end, right evidence without the table's entry. -/
elab "size " k:num : command => do
  let n := k.getNat
  let c : TSyntax `num := quote (part n)
  let c' : TSyntax `num := quote (part n + 1)
  let tag (s : String) : TSyntax `str := quote s!"{s}-{n}"
  let ask ← `((boxes.replyAny (Request.any (boxes.input 5 $k)) runBoxes))
  elabCommand (← `(trial $(tag "right") $ask by (.guards (by_ $c))))
  elabCommand (← `(trial $(tag "first") $ask by (.guards (by_ $c'))))
  elabCommand (← `(trial $(tag "second") $ask by (.guards (second $c))))
  elabCommand (← `(trial $(tag "end") $ask by (.guards (ending $c))))
  elabCommand (← `(trial $(tag "disabled") (boxesBare.replyAny (Request.any (boxesBare.input 5 $k)) runBare) by (.guards (by_ $c))))

/-- `edge TAG HI right`, `edge TAG HI wrong`: the largest number up to `HI` at which a copy still accepts right evidence, or names the wrong line, by halving. -/
elab "edge " tag:str hi:num w:ident : command => do
  let right := w.getId == `right
  for name in ["now", "depth", "reading", "place", "numbers", "narrow"] do
    let ok (n : Nat) : CommandElabM Bool := do
      let ask ← `((boxes.replyAny (Request.any (boxes.input 5 $(quote n))) runBoxes))
      let ev ← `((.guards (by_ $(quote (if right then part n else part n + 1)))))
      let id := mkIdent `m107
      let cmd ← match name with
        | "now" => `(#confirm_now $ask by $ev as $id) | "depth" => `(#confirm_depth $ask by $ev as $id) | "reading" => `(#confirm_reading $ask by $ev as $id)
        | "place" => `(#confirm_place $ask by $ev as $id) | "numbers" => `(#confirm_numbers $ask by $ev as $id)
        | _ => `(#confirm_narrow $ask by $ev as $id)
      let (_, there, said) ← run cmd `Cleap.Bridge.M98Client.boxes.m107
      return if right then there else (said.splitOn "line 0 is the first").length == 2
    let mut lo := 1
    let mut up := hi.getNat + 1
    unless ← ok lo do throwError "{name} fails at 1"
    while up - lo > 1 do
      let mid := (lo + up) / 2
      if ← ok mid then lo := mid else up := mid
    IO.println s!"edge\t{name}\t{tag.getString}\t{lo}"

end M107Cases
