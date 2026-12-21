import Cleap.Std.Add
import Cleap.Meta.PairTarget
import Cleap.Meta.Provider
library_module bridge

/-!
# Cleap.Bridge.AddRefRec: the provider of the addition's derived lemma (step E13.1)

doc/TASK-E13.md S1, S2. The pairing generator derives `Cleap.Std.add.toRef_rec`, the reference form of
the library addition's lift, when a pairing reaches `Cleap.Std.add.L` and the lemma isn't there
(`Cleap.Meta.PairGen.recToRef`). Until step E13 every client that imported no module holding it derived
it again: five modules declared it (REPORT-E12 F1, REPORT-E13). This module derives it once and
registers itself as its provider (`#logic_provider`); a client that pairs a query calling the addition
imports it, and the generator then finds the lemma and reuses it.

It holds this owner's derived lemmas only and is imported by those who use them, not by the library's
root: no module gathers every owner's bridges (S2). It sits in `Cleap/Bridge/`, not beside
`Cleap/Std/Add.lean` as the brief says, because the generator it runs lives in a module that imports the
pairing theory's rule modules, which a `Cleap.Std` module may not import (the inventory's table).
-/

run_meta discard <| Cleap.Meta.PairGen.recToRef ``Cleap.Std.add.L

#logic_provider Cleap.Std.add.toRef_rec
