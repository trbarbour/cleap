import Cleap.Bridge.GraphGenPair
import Cleap.Tests.I14Narrow

/-!
# Cleap.Bridge.I14Tests: missing evidence names the import that would make it (step I14, E2)

`Cleap.Tests.I14Narrow` declares a pair query without the owner's public module. This module has it in scope, through
`GraphGenPair`, and that is too late: the evidence is made when the query is declared.
-/

open Cleap.Std Cleap.Tests

#guard_msgs (drop info) in
#logic_pair_source Cleap.Tests.I14Narrow.narrow

#guard_msgs (drop info) in
#logic_graph Cleap.Tests.I14Narrow.narrow public x

/--
error: #logic_graph_sound: missing [Cleap.Tests.I14Narrow.narrow.good]: the query's generated evidence; the module `Cleap.Std.Prod`, whose generator makes this evidence, isn't imported where the query is declared
-/
#guard_msgs in
#logic_graph_sound Cleap.Tests.I14Narrow.narrow

/--
info: #logic_derive_claims Cleap.Tests.I14Narrow.narrow (from its source theorem I14Narrow.narrow.sourceA):
  certified: missing (the query has no generated goodness and typing; the module `Cleap.Std.Prod`, whose generator makes this evidence, isn't imported where the query is declared)
  sound: missing (needs certified)
  covered: missing (the query's generated discovery evidence is missing)
  correct: missing (needs certified, sound and covered)
-/
#guard_msgs in
#logic_derive_claims Cleap.Tests.I14Narrow.narrow
