import Cleap.Meta.Connect
import Cleap.Bridge.Faithful
library_module bridge

/-!
# Cleap.Bridge.BitType: the two-constant type `Bit` and its faithful encoding (step G6.3)

doc/TASK-G6.md U4; Fable's plan for G6. `Bit` was declared by step S2's example module
`Cleap.Bridge.Target`, its encoding by `Cleap.Bridge.Paired` and its `Faithful` instance by
`Cleap.Bridge.Capability`. The pair readers (`Cleap.Bridge.PairEnvKit`) and the pair source emitter
(`Cleap.Meta.PairEnvEmit`) have rules for `Bit`, so a library module must own it: the declarations
moved here unchanged, under their old names; the example modules import this one.
-/

namespace Cleap.Bridge

open Cleap.Source (Val Total)

/-- The user's two-constant type, connected to the runtime as `KicsLean.Bool.L`. -/
inductive Bit where
  | zero
  | one
  deriving DecidableEq, Repr, Inhabited, Lifted

/-- The source value of a target value (V2). -/
def enc : Bit → Val .bit
  | .zero => .zero
  | .one => .one

theorem enc_injective {b c : Bit} (h : enc b = enc c) : b = c := by
  cases b <;> cases c <;> first | rfl | cases h

/-- Every total source bit is the image of a target value, so an iff over `Bit` is the whole
statement. -/
theorem total_enc {v : Val .bit} (h : Total v) : ∃ b, v = enc b := by
  rcases Total.bit_iff.mp h with rfl | rfl
  · exact ⟨.zero, rfl⟩
  · exact ⟨.one, rfl⟩

instance : Faithful Bit .bit where
  enc := enc
  injective := enc_injective
  onto h := let ⟨b, hb⟩ := total_enc h; ⟨b, hb.symm⟩
  total b := by cases b <;> constructor
  ctors := (Bit.zero, Bit.one)
  preserves := ⟨rfl, rfl⟩

end Cleap.Bridge
