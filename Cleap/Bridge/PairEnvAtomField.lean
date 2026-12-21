import Cleap.Bridge.PairEnvKit
library_module bridge

/-!
# Cleap.Bridge.PairEnvAtomField: the class of a field an atom can read (step V14.3; module since step E11.2)

doc/TASK-E11.md D2. `AtomField` was declared in `Cleap.Bridge.PairEnvAtom` together with its instance for
the lifted numbers. The number owner's bridge part (`Cleap.Bridge.PeanoBridge`) now holds that
instance, and it imports the class, never the reverse; so the class sits in this module, below both.
The class keeps its name, `Cleap.Bridge.PairEnvAtom.AtomField` (renaming namespaces to match modules is
out of scope).
-/

namespace Cleap.Bridge.PairEnvAtom

open KicsLean
open Cleap.Bridge.PairEnvKit

/-- **A field the atom can read**: the runtime's reading of a value's ground term is the source
numeral of its encoding. A type whose holes realise every value (`HoleScalar`) is not assumed to
have this; an atom on a field whose type has no instance is refused by name. -/
class AtomField (α : Type) (β : outParam Type) [Semantics α β] [Faithful β .nat]
    [HoleScalar α β .nat] : Prop where
  read_gr : ∀ u : β, KicsLean.N.L.decode (HoleScalar.gr (α := α) u) = (Faithful.enc u).num?

end Cleap.Bridge.PairEnvAtom
