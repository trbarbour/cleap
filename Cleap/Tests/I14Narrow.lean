import Cleap.Meta.Surface
import Cleap.Std.ProdInst
import Cleap.Std.Peano

/-!
# Cleap.Tests.I14Narrow: a pair query declared without the generator for pairs (step I14, E2)

Test module. The generator that makes goodness and discovery evidence for a pair result is in the owner's public
module, `Cleap.Std.Prod`. This module imports only a part of the owner, so the query lifts and nothing is made for it.
Read by `Cleap.Bridge.I14Tests`, whose messages say what is missing.
-/

namespace Cleap.Tests.I14Narrow

open Cleap Cleap.Std

/-- A pair with a public input, declared where no generator makes its evidence. -/
@[logic] def narrow : N × N := let x : N := free; (x, x)

end Cleap.Tests.I14Narrow
