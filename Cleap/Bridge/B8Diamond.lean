import Cleap.Bridge.B8Client
import Cleap.Bridge.B7FastB
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Step B8: the command's re-check in a merged environment (Fable's ruling 1, item 5)

The statement a joint source theorem must have is rebuilt at each use, from the query's context and
reading (fixed by the declaring module) and from the encoding and joint semantics that instance
resolution selects **here**. A module may change the last two: here a local instance of
`Faithful (N × N) _` (lawful, equal to the registered one as a function, written behind an
irreducible definition) takes priority over the one `qa.sourceA` was registered with (generated since step V11). The registration
in `Cleap.Bridge.B8Client` is then not this module's statement, and the command refuses, naming the
encoding, before adding anything. Registration alone, checked in another module, would not see it.

Step E8.4 (T4 of doc/TASK-E8.md; H6, H7): the refusal shows the encoding's expression in the
registered theorem's type beside the one elaborated here (with explicit instances, since the two
print alike otherwise), and says that a transport theorem is the way across: the two encodings agree
as functions, and are still two statements.
-/

namespace Cleap.Bridge.B8Diamond

open KicsLean Cleap.Bridge
open Cleap.Bridge.P11Query
open Cleap.Std (N)

/-- The registered pair encoding, behind a wall: equal to `Prod.encProd`, but not by unfolding at
the default transparency. -/
@[irreducible] def encW : N × N → Cleap.Source.Val (.pair .nat .nat) := Cleap.Bridge.encProd

theorem encW_eq : encW = Cleap.Bridge.encProd := by unfold encW; rfl

/-- A faithful encoding of pairs of numbers with the same field reads as the registered one, whose
encoding is `encW`: lawful, and equal to the registered one as a function, but not definitionally
at the default transparency. -/
@[instance_reducible] def faithfulW : Faithful (N × N) (.pair .nat .nat) where
  enc := encW
  injective h := Cleap.Bridge.encProd_injective (by rw [encW_eq] at h; exact h)
  onto h := by rw [encW_eq]; exact Cleap.Bridge.encProd_onto h
  total p := by rw [encW_eq]; exact Cleap.Bridge.encProd_total p
  ctors := (fun p => Faithful.enc p.1, fun p => Faithful.enc p.2)
  preserves p := by rw [encW_eq]; rfl

attribute [local instance 2000] faithfulW

/--
error: #logic_derive_claims: the registered joint source theorem `Cleap.Bridge.P11Query.qa.sourceA` of `Cleap.Bridge.P11Query.qa` does not have the statement the query fixes
  SourceLevelA qa.ctx
    (Source.Tm.free.let_
      (((Source.Tm.var Source.Var.here).fst.let_
            (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Source.Tm.var Source.Var.here)))
    Faithful.enc qa.L
It states
  SourceLevelA qa.ctx
    (Source.Tm.free.let_
      (((Source.Tm.var Source.Var.here).fst.let_
            (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Source.Tm.var Source.Var.here)))
    Faithful.enc qa.L
differs in: the encoding
the encoding, in the theorem's type:
  @Faithful.enc (Prod N N) (Source.Ty.nat.pair Source.Ty.nat)
    (@instFaithfulProd N N Source.Ty.nat Source.Ty.nat instFaithfulNNat instFaithfulNNat)
and rebuilt here:
  @Faithful.enc (Prod N N) (Source.Ty.nat.pair Source.Ty.nat) faithfulW
Two encodings or instances that agree as functions are still different statements: a transport theorem from the checked statement to this one is the way across; nothing is transported automatically (H7 of doc/TASK-E8.md).
Nothing is added (C2 of doc/TASK-B8.md).
-/
#guard_msgs in
#logic_derive_claims qa at Cleap.Bridge.B7FastB.fast

end Cleap.Bridge.B8Diamond
