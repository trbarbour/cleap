theorem CleapLibraryModule.Cleap.Source.Syntax.source : True := trivial
/-!
# Source syntax (step S1, decisions S1a and S1b)

The first slice of CLeaP's source language, given a meaning of its own without the lifter,
lifted types, decision maps or search (L15, D34, Q12). Lean core only; this library imports
nothing from `KicsLean` or `Cleap` (enforced by `scripts/check-source-deps.sh`).

* Types (S1a): one two-constructor data type `bit` (`zero`, `one`) and pairs; since step S3
  (G5) also the natural numbers `nat` (`nzero`, `succ`).
* Step S3 (G6, G7): unknowns (`free`), strict equality (`eq`, written `a =:= b`) and guards
  (`guard`, written `c &> e`). An equality is `bit`-valued, as the surface `=:=` is
  `Bool`-valued (`Bool` reads as `bit`, `true` as `one`): it derives `one` (success) and
  never `zero`; a guard continues only on `one`.
* Binding (S1b): intrinsically scoped and typed de Bruijn indices. A term `Tm Γ a` is well
  scoped and well typed by construction, so capture (E7) cannot even be written.
* Renamings `Ren Γ Δ` are context morphisms; `Tm.rename` acts on terms (used for R1 and R2).
* Substitutions `Sub Γ Δ` exist only for the negative control N2 (`Controls.lean`): the real
  semantics never substitutes.
-/

namespace Cleap.Source

/-- Source types (S1a): the two-constructor data type and pairs. -/
inductive Ty : Type where
  | bit : Ty
  | pair (a b : Ty) : Ty
  /-- Natural numbers (step S3, G5). -/
  | nat : Ty
  deriving DecidableEq, Repr

/-- Typed contexts: the innermost binding is the head. -/
abbrev Ctx : Type := List Ty

/-- Intrinsically typed de Bruijn indices (S1b): `Var Γ a` is a proof that `a` occurs in `Γ`,
together with the position at which it occurs. -/
inductive Var : Ctx → Ty → Type where
  | here {Γ : Ctx} {a : Ty} : Var (a :: Γ) a
  | there {Γ : Ctx} {a b : Ty} : Var Γ a → Var (b :: Γ) a
  deriving DecidableEq, Repr

/-- The relation of a linear atom (step C3d): `≤ 0` or `= 0`. -/
inductive Rel : Type where
  | le
  | eq
  deriving DecidableEq, Repr

/-- The operation of a checked conditional (step N3): `monus a b` is `a - b`, checked by
`b ≤ a`. One constructor; a second waits for a use (D35's accepted conditions). -/
inductive Op2 : Type where
  | monus
  deriving DecidableEq, Repr

/-- Source terms (S1a; S3). No functions; since step N3 the recursor `recNat` and the checked
conditional `checked`.

* `let_ e₁ e₂` binds `e₁` as index `here` in `e₂`;
* `choice e₁ e₂` is `e₁ <|> e₂`;
* `failed` has no value;
* `caseBit s t f` inspects `s` and continues with `t` on `zero`, `f` on `one`. -/
inductive Tm : Ctx → Ty → Type where
  | var {Γ : Ctx} {a : Ty} : Var Γ a → Tm Γ a
  | let_ {Γ : Ctx} {a b : Ty} : Tm Γ a → Tm (a :: Γ) b → Tm Γ b
  | choice {Γ : Ctx} {a : Ty} : Tm Γ a → Tm Γ a → Tm Γ a
  | failed {Γ : Ctx} {a : Ty} : Tm Γ a
  | zero {Γ : Ctx} : Tm Γ .bit
  | one {Γ : Ctx} : Tm Γ .bit
  | pair {Γ : Ctx} {a b : Ty} : Tm Γ a → Tm Γ b → Tm Γ (.pair a b)
  | fst {Γ : Ctx} {a b : Ty} : Tm Γ (.pair a b) → Tm Γ a
  | snd {Γ : Ctx} {a b : Ty} : Tm Γ (.pair a b) → Tm Γ b
  | caseBit {Γ : Ctx} {c : Ty} : Tm Γ .bit → Tm Γ c → Tm Γ c → Tm Γ c
  /-- The number zero (S3, G5). -/
  | nzero {Γ : Ctx} : Tm Γ .nat
  /-- The successor (S3, G5). -/
  | succ {Γ : Ctx} : Tm Γ .nat → Tm Γ .nat
  /-- `caseNat s z f` inspects `s`: `z` on zero, `f` with the predecessor bound as `#0` on a
  successor (S3, G5). -/
  | caseNat {Γ : Ctx} {c : Ty} : Tm Γ .nat → Tm Γ c → Tm (.nat :: Γ) c → Tm Γ c
  /-- An unknown (S3, G6): it ranges over the values of its type, not over subterms. -/
  | free {Γ : Ctx} {a : Ty} : Tm Γ a
  /-- Strict equality `a =:= b` (S3, G7): succeeds (`one`) when both sides derive one total
  value. -/
  | eq {Γ : Ctx} {a : Ty} : Tm Γ a → Tm Γ a → Tm Γ .bit
  /-- The guard `c &> e` (S3, G7): `e`'s values, when `c` derives success (`one`). -/
  | guard {Γ : Ctx} {a : Ty} : Tm Γ .bit → Tm Γ a → Tm Γ a
  /-- A linear atom `Σ c · x + k rel 0` over number variables (step C3d, `atom!`): succeeds
  (`one`) when every variable is a total number and the relation holds. Its operands are
  variables, not terms: a surface operand is bound by `let` first. -/
  | atom {Γ : Ctx} (rel : Rel) (ts : List (Int × Var Γ .nat)) (k : Int) : Tm Γ .bit
  /-- Structural recursion on a number (step N3, source function clauses): `recNat s z f`
  is `z` when `s` is zero, and `f` with the predecessor bound as `#1` and the recursive
  result as `#0` when `s` is a successor. The recursive result is bound once, and the
  parameters other than the recursion argument stay fixed. -/
  | recNat {Γ : Ctx} {c : Ty} : Tm Γ .nat → Tm Γ c → Tm (c :: .nat :: Γ) c → Tm Γ c
  /-- The checked conditional `if h : p x y then f x y h else failed` of a tier 2 operation
  `o` on two number variables (step N3, D35): the result of `o` when both are total numbers
  and its condition holds, else no value. The rule reads both variables at once, so it fixes
  no order; the order the runtime makes them known in is operational (D35). -/
  | checked {Γ : Ctx} (o : Op2) (x y : Var Γ .nat) : Tm Γ .nat
  deriving Repr

/-- `coin` abbreviates `zero <|> one`; each occurrence is a fresh expression. -/
def Tm.coin {Γ : Ctx} : Tm Γ .bit := .choice .zero .one

/-! ## Renamings (context morphisms) -/

/-- A renaming from `Γ` to `Δ`: every variable of `Γ` goes to a variable of `Δ` of the same
type. Not required to be injective, so contraction is a renaming too. -/
abbrev Ren (Γ Δ : Ctx) : Type := (a : Ty) → Var Γ a → Var Δ a

/-- Extends a renaming under one more binding. -/
def Ren.lift {Γ Δ : Ctx} {b : Ty} (r : Ren Γ Δ) : Ren (b :: Γ) (b :: Δ)
  | _, .here => .here
  | a, .there x => .there (r a x)

/-- The renaming that skips one new innermost binding (weakening). -/
def Ren.skip {Γ : Ctx} {b : Ty} : Ren Γ (b :: Γ) := fun _ x => .there x

/-- Applies a renaming to a term (structural on the term). -/
def Tm.rename {Γ Δ : Ctx} {a : Ty} (r : Ren Γ Δ) : Tm Γ a → Tm Δ a
  | .var x => .var (r _ x)
  | .let_ e₁ e₂ => .let_ (e₁.rename r) (e₂.rename r.lift)
  | .choice e₁ e₂ => .choice (e₁.rename r) (e₂.rename r)
  | .failed => .failed
  | .zero => .zero
  | .one => .one
  | .pair e₁ e₂ => .pair (e₁.rename r) (e₂.rename r)
  | .fst e => .fst (e.rename r)
  | .snd e => .snd (e.rename r)
  | .caseBit s t f => .caseBit (s.rename r) (t.rename r) (f.rename r)
  | .nzero => .nzero
  | .succ e => .succ (e.rename r)
  | .caseNat s z f => .caseNat (s.rename r) (z.rename r) (f.rename r.lift)
  | .free => .free
  | .eq e₁ e₂ => .eq (e₁.rename r) (e₂.rename r)
  | .guard c e => .guard (c.rename r) (e.rename r)
  | .atom rel ts k => .atom rel (ts.map fun p => (p.1, r _ p.2)) k
  | .recNat s z f => .recNat (s.rename r) (z.rename r) (f.rename r.lift.lift)
  | .checked o x y => .checked o (r _ x) (r _ y)

/-- Weakening: the same term under one more, unused, innermost binding. -/
def Tm.weaken {Γ : Ctx} {a b : Ty} (e : Tm Γ a) : Tm (b :: Γ) a := e.rename Ren.skip

/-! ## Substitutions (only for the negative control N2) -/

/-- A substitution from `Γ` to `Δ`: every variable of `Γ` goes to a term over `Δ`. -/
abbrev Sub (Γ Δ : Ctx) : Type := (a : Ty) → Var Γ a → Tm Δ a

/-- Extends a substitution under one more binding. -/
def Sub.lift {Γ Δ : Ctx} {b : Ty} (s : Sub Γ Δ) : Sub (b :: Γ) (b :: Δ)
  | _, .here => .var .here
  | a, .there x => (s a x).weaken

/-- Applies a substitution to a term (structural on the term). -/
def Tm.subst {Γ Δ : Ctx} {a : Ty} (s : Sub Γ Δ) : Tm Γ a → Tm Δ a
  | .var x => s _ x
  | .let_ e₁ e₂ => .let_ (e₁.subst s) (e₂.subst s.lift)
  | .choice e₁ e₂ => .choice (e₁.subst s) (e₂.subst s)
  | .failed => .failed
  | .zero => .zero
  | .one => .one
  | .pair e₁ e₂ => .pair (e₁.subst s) (e₂.subst s)
  | .fst e => .fst (e.subst s)
  | .snd e => .snd (e.subst s)
  | .caseBit c t f => .caseBit (c.subst s) (t.subst s) (f.subst s)
  | .nzero => .nzero
  | .succ e => .succ (e.subst s)
  | .caseNat c z f => .caseNat (c.subst s) (z.subst s) (f.subst s.lift)
  | .free => .free
  | .eq e₁ e₂ => .eq (e₁.subst s) (e₂.subst s)
  | .guard c e => .guard (c.subst s) (e.subst s)
  -- An atom ranges over variables, and a substitution maps them to terms: the controls of N2
  -- never meet an atom, so it is mapped to `failed` rather than given a reading.
  | .atom _ _ _ => .failed
  | .checked _ _ _ => .failed
  | .recNat t z f => .recNat (t.subst s) (z.subst s) (f.subst s.lift.lift)

/-- The substitution that replaces the innermost variable by `e` and renumbers the rest. -/
def Sub.single {Γ : Ctx} {b : Ty} (e : Tm Γ b) : Sub (b :: Γ) Γ
  | _, .here => e
  | _, .there x => .var x

/-- `body[e/x]` for the innermost variable `x`. -/
def Tm.subst0 {Γ : Ctx} {a b : Ty} (body : Tm (b :: Γ) a) (e : Tm Γ b) : Tm Γ a :=
  body.subst (Sub.single e)

end Cleap.Source
