import Cleap.Meta.PairGen
import Cleap.Meta.Provider

/-!
# Cleap.Tests.E13Base: a recursion for the competing-providers fixture (step E13.2, T2)

doc/TASK-E13.md S3. `tw`'s reference form `tw.toRef_rec` is derived by `Cleap.Tests.E13ProvA`, which
registers itself as its provider, and again by `Cleap.Tests.E13SibB`, which doesn't import it.
`Cleap.Tests.E13JointAB` and `Cleap.Tests.E13JointBA` import the two in each order. Fixtures: the
production audit leaves them out, since a joint importer is refused.
-/

open Cleap.Std (N)

namespace Cleap.Tests.E13Base

/-- Addition under a fixture name. -/
@[logic] def tw : N → N → N
  | .zero, y => y
  | .succ x, y => .succ (tw x y)

end Cleap.Tests.E13Base
