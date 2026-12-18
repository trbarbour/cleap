import Cleap.Bridge.Extract
import Cleap.Bridge.Mutants
import Cleap.Std.Bool

/-!
# Cleap.Bridge.ExtractTests: the extraction reader against S1's trees (doc/TASK-S2.md, X1–X3)

* **X1.** The source terms read from the declarations of `Cleap.Bridge.Target` are S1's
  hand-written trees (or `SourceTrees`'), by `rfl`. So each paired theorem of
  `Cleap.Bridge.Paired` is about the user's declaration, up to the trusted reader.
* **X2.** Capture, which S1 could not express with de Bruijn indices (REPORT-S1, finding 1):
  shadowed names are read to the binder they refer to.
* **X3.** Constructs outside the fragment are rejected with a message.
-/

namespace Cleap.Bridge.ExtractTests

open Cleap.Source Cleap.Source.Examples Cleap.Bridge

/-! ## X1: the queries of step S2 -/

theorem x1_e1b : source% Cleap.Bridge.e1b = Examples.e1b := rfl
theorem x1_e2b : source% Cleap.Bridge.e2b = Examples.e2b := rfl
theorem x1_e3 : source% Cleap.Bridge.e3 = Examples.e3 := rfl
theorem x1_e1p : source% Cleap.Bridge.e1p = SourceTrees.e1p := rfl
theorem x1_e5 : source% Cleap.Bridge.e5 = SourceTrees.e5m := rfl

/-- The paired theorem P1, restated about the term read from the declaration `e1b`. -/
theorem p1_decl (b : Bit) : Obs (source% Cleap.Bridge.e1b) (enc b) ↔ KicsLean.answersRaw e1b.L b := p1 b

/-- Alternatives written in the other order are read by constructor, not by position. -/
@[logic] def swapped : Bit :=
  match (Bit.zero <|> Bit.one : Bit) with
  | .one => .zero
  | .zero => .one

theorem x1_swapped : source% swapped = (.caseBit .coin .one .zero : Tm [] .bit) := rfl

/-! ## X2: capture -/

set_option linter.unusedVariables false in
/-- E7: `let x := coin; let x := one; x`. Both binders are named `x` on purpose. -/
@[logic] def e7 : Bit :=
  let x : Bit := Bit.zero <|> Bit.one
  let x : Bit := Bit.one
  x

theorem x2_e7 : source% e7 = Examples.e7 := rfl

/-- The outer `x` is used after an inner `x` that shadows it, inside a pair. -/
@[logic] def shadowPair : Bit × Bit :=
  let x : Bit := Bit.zero <|> Bit.one
  ((let x : Bit := Bit.one; x), x)

theorem x2_shadowPair : source% shadowPair =
    (.let_ .coin (.pair (.let_ .one v0) v0) : Tm [] (.pair .bit .bit)) := rfl

/-- A pattern variable named like an outer binder refers to the field, and the outer binder
stays reachable after the match. -/
@[logic] def shadowMatch : Bit × Bit :=
  let x : Bit := Bit.zero
  let y : Bit := Bit.one
  (match (y, x) with | (x, _) => x, x)

theorem x2_shadowMatch : source% shadowMatch =
    (.let_ .zero (.let_ .one (.pair (.let_ (.pair v0 (.var (.there .here))) (.fst v0))
      (.var (.there .here)))) : Tm [] (.pair .bit .bit)) := rfl

/-- A source redex is read as a `let`, never beta-reduced: beta-reduction would duplicate the
choice, and `caseBit coin coin zero` would observe `one`, which the generated code (which binds
the argument once) never answers (Codex on PR 44). -/
@[logic] def redex : Bit :=
  (fun x : Bit => match x with | .zero => x | .one => .zero) (Bit.zero <|> Bit.one)

theorem x1_redex : source% redex = (.let_ .coin (.caseBit v0 v0 .zero) : Tm [] .bit) := rfl

/-! ## X3: outside the fragment -/

/-- A pair `match` whose body inspects no field demands the pair in the generated code but
not in a source `let`, so it is rejected (Codex on PR 44). -/
@[logic] def ignoresPair : Bit :=
  match ((failed : Bit), (failed : Bit)) with
  | (_, _) => Bit.zero

/--
error: source%: a pair `match` whose body does not first inspect a field is not in the fragment: the `match` demands the pair, a source `let` would not
  match (Logic.failed, Logic.failed) with
  | (fst, snd) => Bit.zero
-/
#guard_msgs in
example : Tm [] .bit := source% ignoresPair


@[logic] def callsOther : Bit := e1b

/-- Since step B2 (B2.4) a call of a non-recursive `@[logic]` declaration is read: with no
arguments, as the callee's term. Before, it was refused as a call to another definition. -/
example : source% callsOther = source% e1b := rfl

/-- A declaration with parameters is read open in them (after K2, H13): `force a b` is a term
over `[b, a]`, `b` innermost. -/
theorem x_force_open : source% force =
    (.caseBit (.var (.there .here)) (.var .here) (.var .here) : Tm [.bit, .bit] .bit) := rfl

/-- A parameter of function type is not a source binder. -/
@[logic] def applyTo (f : Bit → Bit) : Bit := f Bit.zero

/--
error: source%: unsupported type
  Bit → Bit
(only a type with two constants, a Peano-shaped type, and pairs of such types)
-/
#guard_msgs in
example : Unit := (fun _ => ()) (source% applyTo)

/-- Since step S3 `free` is in the fragment (it was rejected here in step S2). -/
@[logic] def usesFree : Bit := let x : Bit := free; x

theorem x1_usesFree : source% usesFree = (.let_ .free v0 : Tm [] .bit) := rfl

-- `Bool`'s lift: its owner `Cleap.Std.Bool` (step E3, H8), imported above.

/-- `=:=` and `&>` at `Bit` (step S3): `let x := free; (x =:= one) &> x`. -/
@[logic] def guardedBit : Bit :=
  let x : Bit := free
  (x =:= Bit.one) &> x

theorem x1_guardedBit : source% guardedBit =
    (.let_ .free (.guard (.eq v0 .one) v0) : Tm [] .bit) := rfl

/-- error: source%: `Bit.zero` is not a `@[logic]` definition (no `Bit.zero.L`) -/
#guard_msgs in
example : Tm [] .bit := source% Bit.zero

end Cleap.Bridge.ExtractTests
