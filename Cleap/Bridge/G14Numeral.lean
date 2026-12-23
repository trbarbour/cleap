import Cleap.Bridge.ChoiceBind
import Cleap.Bridge.PairEnvAtom
library_module bridge

/-!
# Cleap.Bridge.G14Numeral: numerals in a pair's fields (step G14.1)

doc/TASK-G14.md Y1 to Y3. The readers the joint route of `#logic_pair_source` needs for a constant:

* `FS.det`, `FC.det`: a field whose source term is **deterministic** (`DetT e f`: a numeral, a variable,
  their successors) and whose runtime term reads the same value (`Reads`). The field is that value. No
  unknown is introduced for it (Y1, Y2): the realisation is the one of the query's own bindings, and an empty
  one for a query without any.

An atom over numerals (Y3) is a case of the reader of an atom over numbers, `Cleap.Bridge.G15Atom` (step G15.2).
-/

namespace Cleap.Bridge.G14Numeral

open KicsLean
open Cleap.Source (Val Ty Tm Derives Env Ctx)
open Cleap.Bridge.PairFrame
open Cleap.Bridge.PairEnvKit
open Cleap.Bridge.DetBind (DetT)
open Cleap.Bridge.ChoiceBind (Reads)

section Field

variable {Γ : Ctx} {S : TypingCtx} {E : Valuation → Env Γ} {e : Tm Γ .nat} {f : Env Γ → Val .nat}
  {t : Cleap.Std.N.L}

/-- **A deterministic field**, soundness: an instance of the runtime term is a value of the source
term. -/
theorem FS.det (d : DetT e f) (h : Reads S (fun σ => f (E σ)) t) : FS (β := Cleap.Std.N) S E e t :=
  fun σ u hσ i => (d.derives _ _).mpr ((h σ hσ u).mp i)

/-- **A deterministic field**, completeness keeping the valuation. -/
theorem FC.det (d : DetT e f) (h : Reads S (fun σ => f (E σ)) t) : FC (β := Cleap.Std.N) S E e t :=
  fun σ u hσ d' => (h σ hσ u).mpr ((d.derives _ _).mp d')

end Field

end Cleap.Bridge.G14Numeral
