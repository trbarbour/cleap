import Cleap.Bridge.ReadingTests
import Cleap.Bridge.PairUnifyGen
import Cleap.Tests.AtomSurface

/-!
# Generated typing and bounds of atom queries (step S4, A4: E7; A3)

Before step S4 the typing walker stopped at `atom!` (REPORT-P1 F10): `gq` and `z7` were typed by
hand. The walker now goes through the lifted wrapper `T.L.toRef (T.L.ofRef …)` with `toRef_typed`
and `ofRef_typed`, then `Cleap.linAtom_typed'` and one goal per operand (`OpsTyped`). The four
queries the brief names are typed by the generator, with their conservation, and get the generated
bound on alternatives (A3). `z7` is pinned in `Cleap.Tests.RunGenerated` and `Cleap.Tests.AltBound`.
-/

/-- info: Cleap.Bridge.ReadingTests.gq: typed: Cleap.Bridge.ReadingTests.gq.typed; conserving: Cleap.Bridge.ReadingTests.gq.wellTyped_iff_raw -/
#guard_msgs in #logic_typing Cleap.Bridge.ReadingTests.gq
/-- info: Cleap.Bridge.PairUnifyGen.t6: typed: Cleap.Bridge.PairUnifyGen.t6.typed; conserving: Cleap.Bridge.PairUnifyGen.t6.wellTyped_iff_raw -/
#guard_msgs in #logic_typing Cleap.Bridge.PairUnifyGen.t6
/-- info: Cleap.Tests.AtomSurface.twoGuards: typed: Cleap.Tests.AtomSurface.twoGuards.typed; conserving: Cleap.Tests.AtomSurface.twoGuards.wellTyped_iff_raw -/
#guard_msgs in #logic_typing Cleap.Tests.AtomSurface.twoGuards

/-- info: Cleap.Bridge.ReadingTests.gq: bounded: Cleap.Bridge.ReadingTests.gq.alts -/
#guard_msgs in #logic_alts Cleap.Bridge.ReadingTests.gq
/-- info: Cleap.Bridge.PairUnifyGen.t6: bounded: Cleap.Bridge.PairUnifyGen.t6.alts -/
#guard_msgs in #logic_alts Cleap.Bridge.PairUnifyGen.t6
/-- info: Cleap.Tests.AtomSurface.twoGuards: bounded: Cleap.Tests.AtomSurface.twoGuards.alts -/
#guard_msgs in #logic_alts Cleap.Tests.AtomSurface.twoGuards

/-- `t6`'s common branching bound, generated. -/
example : ∀ n, KicsLean.BBranching Cleap.Bridge.PairUnifyGen.t6.ctx
    (Cleap.Bridge.PairUnifyGen.t6.L n KicsLean.Supply.root) 2 :=
  Cleap.Bridge.PairUnifyGen.t6.bbranching

/-- info: 'Cleap.Bridge.PairUnifyGen.t6.typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairUnifyGen.t6.typed
/-- info: 'Cleap.Bridge.PairUnifyGen.t6.bbranching' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairUnifyGen.t6.bbranching
