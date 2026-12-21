import Cleap.Bridge.Faithful
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.FaithfulProd: the faithful encoding of a pair, from its fields' (step P7.1, G1)

doc/TASK-P7.md M1, G1; doc/DESIGN.md D32, D34. A pair result is encoded field by field:
`enc (x, y) = pair (enc x) (enc y)`. One generic instance, `instFaithfulProd`, gives
`Faithful (β₁ × β₂) (pair a b)` from `Faithful β₁ a` and `Faithful β₂ b`, and every law of the
class is proved from the fields' laws. No encoding is written per query: a nested pair
(`N × (N × N)`) is found by instance resolution (G6).

**Law 4 for a pair** (Fable's ruling; `doc/reports/REPORT-P7.md` F1). `Ctors β (pair a b)` lists
the field reads, here `(enc ∘ fst, enc ∘ snd)`, and `Preserves` says `enc p = pair (f p) (g p)`;
`enc_pair` is its corollary at a constructed pair. As for `bit` and `nat`, the law has content
relative to `ctors`, which registration must check: that the reads are the fields' registered
encodings after the projections, recursively for a nested pair (`checkFaithfulCtors` has no pair
case yet; B6 owns it).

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

/-- **G1.** The faithful encoding of a pair type, from its fields'. Law 4: the field reads are the
fields' encodings after the projections. -/
instance instFaithfulProd : Faithful (β₁ × β₂) (.pair a b) where
  enc := encProd
  injective := encProd_injective
  onto := encProd_onto
  total := encProd_total
  ctors := (fun p => Faithful.enc p.1, fun p => Faithful.enc p.2)
  preserves _ := rfl

/-- **G1, law 4 at a constructed pair**: the encoding of a pair is the pair of its fields'
encodings. -/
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
