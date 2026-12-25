import Cleap.Bridge.V34Matrix

/-!
Every option that Lean has registered here, tried on this step's units and two lifted ones (step V34, item 2):
`lake env lean scripts/v34/options.lean`, 3 minutes. A Boolean option is given its other value, and a number 0, 1 and
10 times its own. An option without either is counted and left alone, and so is one that only traces, profiles or
lints. It prints each option with which an answer of production's checker, or of the repaired validator on the fixed
statement, is another one, reason included.
-/

open Lean Meta Cleap.Bridge Cleap.Bridge.V34Matrix

/-- What is asked: production about a lifted unit that it admits and one that it doesn't, and both validators about
the right units and the controls of this step. -/
def questions : List (String × MetaM String) :=
  (["List.filter", "Cleap.Bridge.V26Tests.discard"].map fun n =>
    (n, return V26Tests.exceptionText (← Cleap.Meta.PairGen.checkedUnit (n.toName ++ `G)))) ++
  (right ++ wrong).flatMap fun t => [
    (s!"{t.name}, current", return (← V31Check.current t.unit t.thm).text),
    (s!"{t.name}, fixed", return (← onFixed t).text)]

def ask (q : MetaM String) (o : Options) : MetaM String :=
  tryCatchRuntimeEx (withOptions (fun _ => o) q) fun _ => return "throws"

#eval show MetaM Unit from do
  let own ← getOptions
  let decls ← getOptionDecls
  let plain ← questions.mapM fun (_, q) => ask q own
  let mut (tried, other, changed) := (0, 0, 0)
  for (name, d) in decls.toList do
    let quiet := [`trace, `profiler, `linter, `diagnostics, `debug].contains name.getRoot
    let values : List DataValue := if quiet then [] else match d.defValue with
      | .ofBool b => [.ofBool !(own.getBool name b)]
      | .ofNat n => [.ofNat 0, .ofNat 1, .ofNat (10 * n + 10)]
      | _ => []
    if values.isEmpty then other := other + 1
    for v in values do
      tried := tried + 1
      let o := own.insert name v
      let now ← questions.mapM fun (_, q) => ask q o
      let diff := (questions.zip (plain.zip now)).filter fun (_, a, b) => a != b
      unless diff.isEmpty do
        changed := changed + 1
        let turned := diff.filter fun (_, a, b) => a.startsWith "proved" != b.startsWith "proved" ||
          a.startsWith "accepted" != b.startsWith "accepted"
        let gained := diff.filter fun (_, a, b) => (b.startsWith "proved" || b.startsWith "accepted") &&
          !(a.startsWith "proved" || a.startsWith "accepted")
        IO.println s!"{name} := {v}: {if turned.isEmpty then "another reason" else
          if gained.isEmpty then "REFUSED NOW" else "ACCEPTED NOW"}: {
          ", ".intercalate ((if turned.isEmpty then diff else turned).map (·.1.1))}"
  IO.println s!"{decls.size} options, {tried} values tried, {other} options that are not tried, {
    changed} values with another answer"
  unless (← questions.mapM fun (_, q) => ask q own) == plain do throwError "the plain answers have changed"
