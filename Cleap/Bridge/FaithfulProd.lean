import Cleap.Bridge.Faithful

/-!
# Cleap.Bridge.FaithfulProd: the faithful encoding of a pair, from its fields' (step P7.1, G1)

doc/TASK-P7.md M1, G1; doc/DESIGN.md D32, D34. A pair result is encoded field by field:
`enc (x, y) = pair (enc x) (enc y)`. One generic instance, `instFaithfulProd`, gives
`Faithful (β₁ × β₂) (pair a b)` from `Faithful β₁ a` and `Faithful β₂ b`, and every law of the
class is proved from the fields' laws. No encoding is written per query: a nested pair
(`N × (N × N)`) is found by instance resolution (G6).

**Law 4 for a pair** (Fable's ruling; `doc/reports/REPORT-P7.md` F1). `Ctors β a` names only `β`,
so it can't list the fields' constructors. The pair case of `Ctors` is `PUnit` and its
`Preserves` is `True`; the law itself is `enc_pair` below, together with the requirement that the
instance used is this generic one (for registration to check by identity, as it checks `ctors`
for `bit` and `nat`). A law stated through "field reads" `f, g : β → Val _` with
`enc p = pair (f p) (g p)` would be vacuous: any total encoding meets it, a swapped one included.

Also here: `Bool` as `bit` (`false` is `zero`, `true` is `one`), for the runtime's own Booleans
(`KicsLean.Bool.L`'s meaning is `Bool`), so that step P5's pair-of-bits programs have a
registered encoding.
-/

namespace Cleap.Bridge

open Cleap.Source (Val Ty Total)

/-! ## `Bool` as `bit` -/

/-- The source value of a Boolean: `false` is `zero`, `true` is `one` (declaration order). -/
def encBool : Bool → Val .bit
  | false => .zero
  | true => .one

instance instFaithfulBool : Faithful Bool .bit where
  enc := encBool
  injective {x y} h := by cases x <;> cases y <;> first | rfl | cases h
  onto {v} h := by
    cases h with
    | zero => exact ⟨false, rfl⟩
    | one => exact ⟨true, rfl⟩
  total b := by cases b <;> constructor
  ctors := (false, true)
  preserves := ⟨rfl, rfl⟩

theorem faithful_bool_enc : (Faithful.enc : Bool → Val .bit) = encBool := rfl

/-! ## Pairs (G1) -/

section Prod

variable {β₁ β₂ : Type} {a b : Ty} [f₁ : Faithful β₁ a] [f₂ : Faithful β₂ b]

/-- The encoding of a pair: each field by its own encoding. -/
def encProd (p : β₁ × β₂) : Val (.pair a b) := .pair (Faithful.enc p.1) (Faithful.enc p.2)

/-- Law 1, from the fields' injectivity. -/
theorem encProd_injective {p q : β₁ × β₂} (h : encProd (a := a) (b := b) p = encProd q) :
    p = q := by
  obtain ⟨x₁, y₁⟩ := p
  obtain ⟨x₂, y₂⟩ := q
  simp only [encProd, Val.pair.injEq] at h
  rw [f₁.injective h.1, f₂.injective h.2]

/-- Law 2, from the fields' surjectivity onto total values. -/
theorem encProd_onto {v : Val (.pair a b)} (h : Total v) : ∃ p : β₁ × β₂, encProd p = v := by
  cases h with
  | pair h₁ h₂ =>
    obtain ⟨x, hx⟩ := f₁.onto h₁
    obtain ⟨y, hy⟩ := f₂.onto h₂
    exact ⟨(x, y), by rw [encProd, hx, hy]⟩

/-- Law 3, from the fields' totality. -/
theorem encProd_total (p : β₁ × β₂) : Total (encProd (a := a) (b := b) p) :=
  .pair (f₁.total p.1) (f₂.total p.2)

/-- **G1.** The faithful encoding of a pair type, from its fields'. Law 4 is `enc_pair`. -/
instance instFaithfulProd : Faithful (β₁ × β₂) (.pair a b) where
  enc := encProd
  injective := encProd_injective
  onto := encProd_onto
  total := encProd_total
  ctors := PUnit.unit
  preserves := trivial

/-- **G1, law 4 for products**: the encoding of a pair is the pair of its fields' encodings. -/
@[simp] theorem enc_pair (x : β₁) (y : β₂) :
    (Faithful.enc (x, y) : Val (.pair a b)) = .pair (Faithful.enc x) (Faithful.enc y) := rfl

/-- The registered encoding of a pair type is `encProd`. -/
theorem faithful_prod_enc : (Faithful.enc : β₁ × β₂ → Val (.pair a b)) = encProd := rfl

end Prod

end Cleap.Bridge

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.instFaithfulProd' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.instFaithfulProd
/-- info: 'Cleap.Bridge.enc_pair' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.enc_pair
