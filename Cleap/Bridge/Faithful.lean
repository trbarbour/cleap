import Cleap.Source.Value

/-!
# Cleap.Bridge.Faithful: faithful encodings of result types (step S3, G2; D32)

doc/TASK-S3.md, S3.0, C1. The capability `source` relates the answers `b : β` of a query to
the observations of its source term at `enc b`. A true theorem with a useless `enc` (constant,
or swapping two constructors) would certify nothing, so the encoding is fixed per result type
by an instance of `Faithful β a`, with four laws:

1. **injective**: distinct answers are distinct observations;
2. **onto**: every total source value of `a` encodes some answer, so an `iff` over `β` is the
   whole statement;
3. **total**: every answer encodes a total value (an observation, never one with `⊥` in it);
4. **preserves constructors**: `ctors` lists `β`'s constructors as the reader `source%` reads
   them, and `enc` sends each to the source constructor of the same meaning (`Preserves`).

Law 4 is kernel-checked relative to `ctors`. That `ctors` *are* `β`'s constructors, in the
order the reader uses, is not expressible in the kernel without naming `β`'s recursor; the
registration of a `source` theorem checks it (`Cleap.Meta.checkFaithfulCtors`, by `isDefEq`
against `β`'s declared constructors), and `#logic_encoding β` reports it.

Instances: `Bit` (step S2's two-constant type) as `bit`, in `Cleap.Bridge.Capability`, and the
Peano numbers of the tests, `Cleap.Tests.N`, as `nat`, in `Cleap.Bridge.OpenPaired`. (The two
cannot share a module: both `Cleap.Bridge.Target` and `Cleap.Tests.Basic` derive `Lifted` for
`Prod`.) This module imports only the source layer. Pairs are not query results in this slice, so `Ctors β (pair a b)`
is empty and no instance for a pair type exists.
-/

namespace Cleap.Bridge

open Cleap.Source (Val Ty Total)

/-- The constructors of a Lean type, by the source type the reader reads it as: the two
constants of a `bit` type in declaration order; the zero and the successor of a `nat` type. -/
def Ctors (β : Type) : Ty → Type
  | .bit => β × β
  | .nat => β × (β → β)
  | .pair _ _ => Empty

/-- Law 4: `enc` sends each listed constructor to the source constructor of the same
meaning. -/
def Preserves {β : Type} : (a : Ty) → Ctors β a → (β → Val a) → Prop
  | .bit, (c₀, c₁), enc => enc c₀ = .zero ∧ enc c₁ = .one
  | .nat, (z, s), enc => enc z = .nzero ∧ ∀ n, enc (s n) = .succ (enc n)
  | .pair _ _, e, _ => nomatch e

/-- **G2.** A faithful encoding of the result type `β` as the source type `a`. -/
class Faithful (β : Type) (a : outParam Ty) where
  /-- The source value of an answer. -/
  enc : β → Val a
  /-- Law 1. -/
  injective : ∀ {x y : β}, enc x = enc y → x = y
  /-- Law 2. -/
  onto : ∀ {v : Val a}, Total v → ∃ b, enc b = v
  /-- Law 3. -/
  total : ∀ b, Total (enc b)
  /-- `β`'s constructors, as the reader reads them (checked at registration). -/
  ctors : Ctors β a
  /-- Law 4. -/
  preserves : Preserves a ctors enc

end Cleap.Bridge
