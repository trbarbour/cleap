import Cleap.Bridge.NegShow

/-!
# Cleap.Bridge.NegExplaining: the form `#logic_neg_show (explaining)`, before anything explains (step M184A)

doc/reports/REPORT-M184A.md, doc/reports/REPORT-M191A.md. `#logic_neg_show (explaining) e` prints the reply of `#logic_neg_show e`, and then how much the evidence excludes. What says it needs the finders' reader, and that is built on the table commands. So the form is declared here, where every client of a table sees it, and
`Cleap.Bridge.M191Explain` gives it its meaning. This file generates nothing: its elaborator only says what to import, so the registration fixture is the other file's.
-/

open Lean Elab

namespace Cleap.Bridge.NegExplaining

/-- The form with the word. It could also be read as a term, the application of something called `explaining`, so it comes first. -/
syntax (name := logicNegShowExplaining) (priority := high) "#logic_neg_show " atomic("(" &"explaining" ") ") term : command

/-- What the form says where nothing explains. Lean asks the newest elaborator first, so this one is asked only in a file that doesn't import the other. -/
@[command_elab logicNegShowExplaining] def elabNotImported : Command.CommandElab := fun _ =>
  throwError m!"{NegTableGen.showCmd} (explaining): the explanation isn't imported here; add `import Cleap.Bridge.NegFind` to the imports of this file"

end Cleap.Bridge.NegExplaining
