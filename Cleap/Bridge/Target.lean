import Cleap

/-!
# Cleap.Bridge.Target: the generated side of step S2 (doc/TASK-S2.md, V1, V4, V5)

The queries of step S2, written as ordinary `@[logic]` declarations over a user type `Bit` with
two constants, which `deriving Lifted` connects to `KicsLean.Bool.L` (step 3i, J1). Pairs occur
only inside a query, never as its result (products are not connected; step R2).

The meaning of the generated code is restated per construct (V4):

* `sem_zero`, `sem_one`, `sem_fail`, `sem_cut`, `sem_choice`, `sem_guard`: the generated
  `Semantics` instance on each constructor of `Bit.L`;
* `sem_coin`: the generated `<|>` of the two constants is `coinS σ i`, the constant that the
  valuation chooses at the choice ID `i`;
* `IsCase.sem`: any generated case function on `Bit` that satisfies the six definitional
  equations of `IsCase` means `caseS`: it inspects its scrutinee's result under `σ`, once.

The valuation `σ` plays the part of the source derivation's choices: one choice ID is one
choice, and every use of a value that carries it sees the same branch.

**Holes (V5).** The queries have no free variables, so their values contain no holes
(`NoHole`). On a hole a generated case narrows, which takes recursion fuel; that belongs to the
next source slice.
-/

namespace Cleap.Bridge

open KicsLean (Valuation Sem Semantics choose ID Constraint NonDet Supply)

/-- The user's two-constant type, connected to the runtime as `KicsLean.Bool.L`. -/
inductive Bit where
  | zero
  | one
  deriving DecidableEq, Repr, Inhabited, Lifted

deriving instance Lifted for Prod

/-! ## The meaning of generated values, per constructor -/

section Sem

variable (σ : Valuation)

@[simp] theorem sem_zero : Semantics.sem σ Bit.L.zero = .value .zero := rfl
@[simp] theorem sem_one : Semantics.sem σ Bit.L.one = .value .one := rfl
@[simp] theorem sem_fail : Semantics.sem σ (NonDet.fail : Bit.L) = .fail := rfl
@[simp] theorem sem_cut : Semantics.sem σ (NonDet.cut : Bit.L) = .cut := rfl

theorem sem_choice (i : ID) (ars : List Nat) (alts : Nat → Bit.L) :
    Semantics.sem σ (NonDet.choice i ars alts : Bit.L) =
      match choose σ i ars with
      | some k => Semantics.sem σ (alts k)
      | none => .fail := by
  show Sem.map Bit.L.ofVal (KicsLean.Bool.L.sem σ (KicsLean.Bool.L.choice i ars _)) = _
  rw [KicsLean.Bool.L.sem.eq_3]
  split <;> rename_i h <;> rw [h] <;> rfl

theorem sem_guard (g : ID) (c : Constraint) (y : Bit.L) :
    Semantics.sem σ (NonDet.guard g c y : Bit.L) = c.gate σ (Semantics.sem σ y) := by
  show Sem.map Bit.L.ofVal (KicsLean.Bool.L.sem σ (KicsLean.Bool.L.guard g c _)) = _
  simp only [KicsLean.Bool.L.sem]
  cases c with
  | bind bs => simp only [Constraint.gate_bind]; cases (Constraint.bind bs).holds σ <;> rfl
  | atom a => rfl

/-- The constant that `σ` chooses at the choice ID `i` of a generated `zero <|> one`; `fail`
when `σ i` is no branch of a binary choice. -/
def coinS (i : ID) : Sem Bit :=
  match choose σ i [0, 0] with
  | some 0 => .value .zero
  | some 1 => .value .one
  | _ => .fail

/-- The generated `zero <|> one` at choice ID `i` means `coinS σ i`. -/
theorem sem_coin (i : ID) :
    Semantics.sem σ (Cleap.choice2 i (fun _ => Bit.L.zero) (fun _ => Bit.L.one)) =
      coinS σ i := by
  show Semantics.sem σ (NonDet.choice i [0, 0] _ : Bit.L) = _
  rw [sem_choice]
  unfold coinS
  rcases choose σ i [0, 0] with _ | _ | _ | k <;> rfl

end Sem

/-! ## Case analysis -/

/-- Case analysis on a result under a valuation: the source rule `caseBit` read on `Sem`.
`fail` and `cut` propagate, and neither branch is looked at. -/
def caseS {β : Type} (s : Sem Bit) (r₀ r₁ : Sem β) : Sem β :=
  match s with
  | .value .zero => r₀
  | .value .one => r₁
  | .fail => .fail
  | .cut => .cut

@[simp] theorem caseS_zero {β : Type} (r₀ r₁ : Sem β) : caseS (.value .zero) r₀ r₁ = r₀ := rfl
@[simp] theorem caseS_one {β : Type} (r₀ r₁ : Sem β) : caseS (.value .one) r₀ r₁ = r₁ := rfl
@[simp] theorem caseS_fail {β : Type} (r₀ r₁ : Sem β) : caseS .fail r₀ r₁ = .fail := rfl

/-- Generated values without holes (V5): built from the constants, `choice`, `fail`, `guard`
and `cut`. -/
inductive NoHole : Bit.L → Prop where
  | zero : NoHole .zero
  | one : NoHole .one
  | choice {i : ID} {ars : List Nat} {alts : Nat → Bit.L} :
      (∀ j, NoHole (alts j)) → NoHole (.choice i ars alts)
  | fail : NoHole .fail
  | guard {g : ID} {c : Constraint} {y : Bit.L} : NoHole y → NoHole (.guard g c y)
  | cut : NoHole .cut

theorem noHole_coin (i : ID) :
    NoHole (Cleap.choice2 i (fun _ => Bit.L.zero) (fun _ => Bit.L.one)) :=
  .choice fun j => by rcases j with _ | _ | j <;> first | exact .zero | exact .one | exact .fail

/-- The six definitional equations of a generated case function on `Bit` with branches `k₀`
and `k₁` (the hole case, which narrows, is left out: V5). Each generated case function proves
them by `rfl` after splitting on the recursion fuel. -/
structure IsCase (F : Bit.L → Bit.L) (k₀ k₁ : Bit.L) : Prop where
  zero : F .zero = k₀
  one : F .one = k₁
  choice : ∀ i ars alts, F (.choice i ars alts) = NonDet.choice i ars (fun j => F (alts j))
  fail : F .fail = NonDet.fail
  guard : ∀ g c y, F (.guard g c y) = NonDet.guard g c (F y)
  cut : F .cut = NonDet.cut

/-- **The case lemma.** A generated case function on a value without holes means `caseS`: its
result is the branch for the constant its scrutinee has under `σ`. -/
theorem IsCase.sem {F : Bit.L → Bit.L} {k₀ k₁ : Bit.L} (hF : IsCase F k₀ k₁) (σ : Valuation)
    {x : Bit.L} (hx : NoHole x) :
    Semantics.sem σ (F x) = caseS (Semantics.sem σ x) (Semantics.sem σ k₀) (Semantics.sem σ k₁) := by
  induction hx with
  | zero => rw [hF.zero]; rfl
  | one => rw [hF.one]; rfl
  | @choice i ars alts _ ih =>
    rw [hF.choice]
    show _ = caseS (Semantics.sem σ (NonDet.choice i ars alts : Bit.L)) _ _
    rw [sem_choice, sem_choice]
    split
    · exact ih _
    · rfl
  | fail => rw [hF.fail]; rfl
  | @guard g c y _ ih =>
    rw [hF.guard]
    show _ = caseS (Semantics.sem σ (NonDet.guard g c y : Bit.L)) _ _
    rw [sem_guard, sem_guard]
    cases c with
    | bind bs =>
      simp only [Constraint.gate_bind]
      split
      · exact ih
      · rfl
    | atom a => rfl
  | cut => rw [hF.cut]; rfl

/-! ## The queries -/

/-- E1b, `let x := coin; same x x`, with `same` written out as nested matches. -/
@[logic] def e1b : Bit :=
  let x : Bit := Bit.zero <|> Bit.one
  match x with
  | .zero => (match x with | .zero => .zero | .one => .one)
  | .one => (match x with | .zero => .one | .one => .zero)

/-- E2b, `same coin coin`: three occurrences of `coin`, as in `Source.Examples.e2b`. -/
@[logic] def e2b : Bit :=
  match (Bit.zero <|> Bit.one : Bit) with
  | .zero => (match (Bit.zero <|> Bit.one : Bit) with | .zero => .zero | .one => .one)
  | .one => (match (Bit.zero <|> Bit.one : Bit) with | .zero => .one | .one => .zero)

/-- E1p: E1b with the two uses of `x` passed through a pair, so that the inner match inspects a
copy of `x` and not `x` itself (see `e1b_inner_known`). -/
@[logic] def e1p : Bit :=
  let x : Bit := Bit.zero <|> Bit.one
  match (x, x) with
  | (a, b) =>
    match a with
    | .zero => (match b with | .zero => .zero | .one => .one)
    | .one => (match b with | .zero => .one | .one => .zero)

/-- E3, `let x := failed; zero`. -/
@[logic] def e3 : Bit := let _x : Bit := failed; Bit.zero

/-- E5, the first field of `(zero, failed)`, by a pair match. -/
@[logic] def e5 : Bit := match (Bit.zero, (failed : Bit)) with | (a, _) => a

end Cleap.Bridge
