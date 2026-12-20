import Cleap.Bridge.GraphGenPair
open Cleap.Std (N)
open Cleap.Std.N
set_option linter.unusedVariables false in
@[logic] def c2q : N × N :=
  let p : N × N := free; let y : N := free; let z : N := N.succ y; atom!(p.1 ≤ y) &> (y, z)
#logic_pair_source c2q
#logic_graph c2q public p
#logic_graph_sound c2q
#logic_graph_covers c2q
set_option linter.unusedVariables false in
@[logic] def c3q : N × N :=
  let y : N := free; let z : N := y <|> N.succ y; (z, z)
#print c3q.L
#check source% c3q
#logic_pair_source c3q
