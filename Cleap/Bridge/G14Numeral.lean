import Cleap.Bridge.ChoiceBind
import Cleap.Bridge.PairEnvAtom
library_module bridge

/-!
# Cleap.Bridge.G14Numeral: numerals in a pair's fields, and an atom over numerals (step G14.1)

doc/TASK-G14.md Y1 to Y3. The readers the joint route of `#logic_pair_source` needs for a constant:

* `FS.det`, `FC.det`: a field whose source term is **deterministic** (`DetT e f`: a numeral, a variable,
  their successors) and whose runtime term reads the same value (`Reads`). The field is that value. No
  unknown is introduced for it (Y1, Y2): the realisation is the one of the query's own bindings, and an empty
  one for a query without any.
* `guard_numerals`: an atom all of whose operands have a value in the environment, against the atom the
  lifted program posts, which has no term left: the linear sum of the operands is in its constant. Both
  hold exactly when the relation holds of that number (Y3).
-/

namespace Cleap.Bridge.G14Numeral

open KicsLean
open Cleap.Source (Val Ty Tm Derives Env Ctx Var Rel linVal)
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

/-- **An atom over numerals** (Y3): where the operands' sum has the value `s` in the environment and the
posted atom has no terms and the constant `s + d`, the source atom succeeds exactly when the posted one is
true, at every valuation. -/
theorem guard_numerals {Γ : Ctx} {ρ : Env Γ} {ops : List (Int × Var Γ .nat)} {s k d : Int}
    (hs : linVal ρ ops = some s) (hk : k = s + d) (r : Rel) (σ : Valuation) :
    (⟨[], k, Cleap.Bridge.PairEnvAtom.relOf r⟩ : LinAtom).truth σ = true ↔
      Derives ρ (.atom r ops d) .one := by
  subst hk
  rw [Derives.atom_one_iff, hs]
  simp only [LinAtom.truth, LinAtom.truthR, LinAtom.sumRead, Option.some.injEq, exists_eq_left',
    Cleap.Bridge.PairEnvAtom.relHolds_relOf]
  rw [Int.zero_add]

end Cleap.Bridge.G14Numeral
