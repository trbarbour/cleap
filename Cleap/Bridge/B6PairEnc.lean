import Cleap.Bridge.FaithfulProd
import Cleap.Meta.Capability

/-!
# Cleap.Bridge.B6PairEnc: the pair case of the constructor check (step B6, F5 of REPORT-P7)

The constructor check accepts a pair encoding when its field reads are the fields' registered
encodings after the projections (`Cleap/Bridge/PairSourceGen.lean` registers `source` for a pair
query). Here, an encoding of `Bool × Bool` whose reads are swapped: every law holds, law 4
included (it is relative to the listed reads), and the check refuses it, naming the read.
-/

namespace Cleap.Bridge.B6PairEnc

open Cleap.Bridge

/-- The swapped encoding: `(x, y)` as the source pair `(y, x)`. Its laws come from the generic
instance at the swapped pair. -/
@[instance_reducible, instance high] def swapped : Faithful (Bool × Bool) (.pair .bit .bit) where
  enc p := Faithful.enc (p.2, p.1)
  injective {x y} h := by
    have h' := instFaithfulProd.injective h
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    simp only [Prod.mk.injEq] at h' ⊢
    exact ⟨h'.2, h'.1⟩
  onto h := by
    obtain ⟨b, hb⟩ := (instFaithfulProd (β₁ := Bool) (β₂ := Bool)).onto h
    exact ⟨(b.2, b.1), hb⟩
  total p := instFaithfulProd.total (p.2, p.1)
  ctors := (fun p => Faithful.enc p.2, fun p => Faithful.enc p.1)
  preserves _ := rfl

/--
error: logic: the faithful encoding
  swapped
lists the first field read
  fun p => Faithful.enc p.snd
where registration expects the field's registered encoding after the projection
  fun p => Faithful.enc p.fst
(F5 of doc/reports/REPORT-P7.md)
-/
#guard_msgs in #logic_encoding Bool × Bool

end Cleap.Bridge.B6PairEnc
