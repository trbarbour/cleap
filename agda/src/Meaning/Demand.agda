{-# OPTIONS --safe --cubical-compatible #-}

-- What a source program means, stated without trees, supplies, reflection or
-- search. A program is a typed expression. Its meaning is a judgement that says
-- which value it yields, by which choices, and how much of each binding that
-- took. `Meaning.Answers` computes the same thing as a bag.
module Meaning.Demand where

open import Kics.Base

------------------------------------------------------------------------
-- Partial values: the part of a value that is demanded. `⊥ᵖ` and `none` are the
-- part that nobody demands.

infixr 6 _⊗_
data Ty : Set where
  nat : Ty
  _⊗_ : Ty → Ty → Ty

data Natᵖ : Set where
  ⊥ᵖ zeroᵖ : Natᵖ
  sucᵖ     : Natᵖ → Natᵖ

data Pairᵖ (A B : Set) : Set where
  none  : Pairᵖ A B
  pairᵖ : A → B → Pairᵖ A B

Part : Ty → Set
Part nat     = Natᵖ
Part (σ ⊗ τ) = Pairᵖ (Part σ) (Part τ)

nothingOf : (τ : Ty) → Part τ
nothingOf nat     = ⊥ᵖ
nothingOf (σ ⊗ τ) = none

-- The joint demand of two uses. The rules join only parts of one value, which
-- can't clash, so the result for a clash is of no interest.
joinᴺ : Natᵖ → Natᵖ → Natᵖ
joinᴺ ⊥ᵖ       q        = q
joinᴺ zeroᵖ    q        = zeroᵖ
joinᴺ (sucᵖ p) (sucᵖ q) = sucᵖ (joinᴺ p q)
joinᴺ (sucᵖ p) ⊥ᵖ       = sucᵖ p
joinᴺ (sucᵖ p) zeroᵖ    = sucᵖ p

joinᵖ : (τ : Ty) → Part τ → Part τ → Part τ
joinᵖ nat     p           q           = joinᴺ p q
joinᵖ (σ ⊗ τ) none        q           = q
joinᵖ (σ ⊗ τ) (pairᵖ a b) none        = pairᵖ a b
joinᵖ (σ ⊗ τ) (pairᵖ a b) (pairᵖ c d) = pairᵖ (joinᵖ σ a c) (joinᵖ τ b d)

-- `partsᴺ p`: the parts of `p` that demand something.
partsᴺ : Natᵖ → List Natᵖ
partsᴺ ⊥ᵖ       = []
partsᴺ zeroᵖ    = zeroᵖ ∷ []
partsᴺ (sucᵖ p) = sucᵖ ⊥ᵖ ∷ wrap (partsᴺ p)
  where
  wrap : List Natᵖ → List Natᵖ
  wrap []       = []
  wrap (q ∷ qs) = sucᵖ q ∷ wrap qs

parts : (τ : Ty) → Part τ → List (Part τ)
parts nat     p           = partsᴺ p
parts (σ ⊗ τ) none        = []
parts (σ ⊗ τ) (pairᵖ a b) = pairs (nothingOf σ ∷ parts σ a)
  where
  row : Part σ → List (Part τ) → List (Pairᵖ (Part σ) (Part τ)) → List (Pairᵖ (Part σ) (Part τ))
  row x []       rest = rest
  row x (y ∷ ys) rest = pairᵖ x y ∷ row x ys rest
  pairs : List (Part σ) → List (Pairᵖ (Part σ) (Part τ))
  pairs []       = []
  pairs (x ∷ xs) = row x (nothingOf τ ∷ parts τ b) (pairs xs)

------------------------------------------------------------------------
-- Expressions. `bindᵉ` and the arguments of `call` are the sharing boundaries.
-- A choice or a call written twice is two evaluations. `rec e z s` is structural
-- recursion on `e`: in `s` the newest variable is the result for the
-- predecessor, and the one before it is the predecessor.

infixl 5 _▸_
data Ctx : Set where
  ∅   : Ctx
  _▸_ : Ctx → Ty → Ctx

data Var : Ctx → Ty → Set where
  here  : ∀ {Γ τ} → Var (Γ ▸ τ) τ
  there : ∀ {Γ σ τ} → Var Γ τ → Var (Γ ▸ σ) τ

infixr 1 _⁇ᵉ_
data Exp  : Ctx → Ty → Set
data Args : Ctx → Ctx → Set
data Exp where
  var   : ∀ {Γ τ} → Var Γ τ → Exp Γ τ
  zeroᵉ : ∀ {Γ} → Exp Γ nat
  sucᵉ  : ∀ {Γ} → Exp Γ nat → Exp Γ nat
  pairᵉ : ∀ {Γ σ τ} → Exp Γ σ → Exp Γ τ → Exp Γ (σ ⊗ τ)
  _⁇ᵉ_  : ∀ {Γ τ} → Exp Γ τ → Exp Γ τ → Exp Γ τ
  failᵉ : ∀ {Γ τ} → Exp Γ τ
  bindᵉ : ∀ {Γ σ τ} → Exp Γ σ → Exp (Γ ▸ σ) τ → Exp Γ τ
  call  : ∀ {Γ Δ τ} → Exp Δ τ → Args Γ Δ → Exp Γ τ
  rec   : ∀ {Γ τ} → Exp Γ nat → Exp Γ τ → Exp (Γ ▸ nat ▸ τ) τ → Exp Γ τ
infixl 4 _▹_
data Args where
  ε   : ∀ {Γ} → Args Γ ∅
  _▹_ : ∀ {Γ Δ σ} → Args Γ Δ → Exp Γ σ → Args Γ (Δ ▸ σ)

-- A part of a value for each variable: what is there, or what is demanded.
Env : Ctx → Set
Env ∅       = ⊤
Env (Γ ▸ τ) = Env Γ × Part τ

unused : (Γ : Ctx) → Env Γ
unused ∅       = tt
unused (Γ ▸ τ) = unused Γ , nothingOf τ

join : (Γ : Ctx) → Env Γ → Env Γ → Env Γ
join ∅       Δ       Θ       = tt
join (Γ ▸ τ) (Δ , p) (Θ , q) = join Γ Δ Θ , joinᵖ τ p q

value : ∀ {Γ τ} → Var Γ τ → Env Γ → Part τ
value here      (ρ , p) = p
value (there x) (ρ , _) = value x ρ

only : ∀ {Γ τ} → Var Γ τ → Part τ → Env Γ
only (here {Γ})        p = unused Γ , p
only (there {σ = σ} x) p = only x p , nothingOf σ

------------------------------------------------------------------------
-- The judgement. `ρ ⊢ e ⇓ (Δ , p)` holds the derivations in which `e` yields `p`
-- when its bindings have the values `ρ`, and demands exactly `Δ` of them.
-- `ρ ⊢ e ⇓? r` adds the one way of not demanding `e`, which costs nothing and
-- meets no choice and no failure.
--
-- A binding is evaluated once, to a value `q`, and every use reads that `q`.
-- The rule for `bindᵉ` requires that the uses together demand exactly `q`. So a
-- choice that nobody looks at is never counted, and one that is looked at twice
-- is counted once.

Yield : Ctx → Ty → Set
Yield Γ τ = Env Γ × Part τ

infix 3 _⊢_⇓_ _⊢_⇓?_ _⊢*_⇓_
_⊢_⇓_  : ∀ {Γ τ} → Env Γ → Exp Γ τ → Yield Γ τ → Set
_⊢_⇓?_ : ∀ {Γ τ} → Env Γ → Exp Γ τ → Yield Γ τ → Set
_⊢*_⇓_ : ∀ {Γ Δ} → Env Γ → Args Γ Δ → Env Γ × Env Δ → Set

-- The same for a recursion whose argument has the value `m`, given the meaning
-- of its two branches. The yield says how much of `m` was demanded.
RecYield : Ctx → Ty → Set
RecYield Γ τ = Env Γ × (Natᵖ × Part τ)

Recursion  : (Γ : Ctx) (τ : Ty) → (Yield Γ τ → Set) → (Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set)
           → Natᵖ → RecYield Γ τ → Set
Recursion? : (Γ : Ctx) (τ : Ty) → (Yield Γ τ → Set) → (Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set)
           → Natᵖ → RecYield Γ τ → Set

_⊢_⇓?_ {Γ} {τ} ρ e y = ((unused Γ , nothingOf τ) ≡ y) ⊎ (ρ ⊢ e ⇓ y)

ρ ⊢ var {τ = τ} x ⇓ y = Σ (Part τ) λ p → (p ∈ parts τ (value x ρ)) × ((only x p , p) ≡ y)
_⊢_⇓_ {Γ} ρ zeroᵉ y   = (unused Γ , zeroᵖ) ≡ y
_⊢_⇓_ {Γ} ρ (sucᵉ e) y = Σ (Yield Γ nat) λ { (Δ , p) → (ρ ⊢ e ⇓? (Δ , p)) × ((Δ , sucᵖ p) ≡ y) }
_⊢_⇓_ {Γ} ρ (pairᵉ {σ = σ} {τ} a b) y =
  Σ (Yield Γ σ) λ { (Δ , p) → (ρ ⊢ a ⇓? (Δ , p)) × Σ (Yield Γ τ) λ { (Θ , q) → (ρ ⊢ b ⇓? (Θ , q)) ×
  ((join Γ Δ Θ , pairᵖ p q) ≡ y) } }
ρ ⊢ a ⁇ᵉ b ⇓ y        = (ρ ⊢ a ⇓ y) ⊎ (ρ ⊢ b ⇓ y)
ρ ⊢ failᵉ ⇓ y         = ⊥
_⊢_⇓_ {Γ} ρ (bindᵉ {σ = σ} {τ} e b) y =
  Σ (Yield Γ σ) λ { (Δ , q) → (ρ ⊢ e ⇓? (Δ , q)) × Σ (Yield (Γ ▸ σ) τ) λ { ((Θ , q′) , p) → ((ρ , q) ⊢ b ⇓ ((Θ , q′) , p)) ×
  ((q′ ≡ q) × ((join Γ Δ Θ , p) ≡ y)) } }
_⊢_⇓_ {Γ} ρ (call {Δ = Φ} {τ} f as) y =
  Σ (Env Γ × Env Φ) λ { (Δ , qs) → (ρ ⊢* as ⇓ (Δ , qs)) × Σ (Yield Φ τ) λ { (qs′ , p) → (qs ⊢ f ⇓ (qs′ , p)) ×
  ((qs′ ≡ qs) × ((Δ , p) ≡ y)) } }
_⊢_⇓_ {Γ} {τ} ρ (rec e z s) y =
  Σ (Yield Γ nat) λ { (Δ , m) → (ρ ⊢ e ⇓ (Δ , m)) ×
  Σ (RecYield Γ τ) λ { (Θ , m′ , p) → Recursion Γ τ (ρ ⊢ z ⇓_) (λ n r → ((ρ , n) , r) ⊢ s ⇓_) m (Θ , m′ , p) ×
  ((m′ ≡ m) × ((join Γ Δ Θ , p) ≡ y)) } }

_⊢*_⇓_ {Γ} ρ ε        y = (unused Γ , tt) ≡ y
_⊢*_⇓_ {Γ} ρ (_▹_ {Δ = Φ} {σ} as a) y =
  Σ (Env Γ × Env Φ) λ { (Δ , qs) → (ρ ⊢* as ⇓ (Δ , qs)) × Σ (Yield Γ σ) λ { (Θ , q) → (ρ ⊢ a ⇓? (Θ , q)) ×
  ((join Γ Δ Θ , (qs , q)) ≡ y) } }

Recursion? Γ τ Z S m y = ((unused Γ , ⊥ᵖ , nothingOf τ) ≡ y) ⊎ Recursion Γ τ Z S m y

Recursion Γ τ Z S ⊥ᵖ       y = ⊥
Recursion Γ τ Z S zeroᵖ    y = Σ (Yield Γ τ) λ { (Δ , p) → Z (Δ , p) × ((Δ , zeroᵖ , p) ≡ y) }
Recursion Γ τ Z S (sucᵖ m) y =
  Σ (RecYield Γ τ) λ { (Δ , m′ , r) → Recursion? Γ τ Z S m (Δ , m′ , r) ×
  Σ (Yield (Γ ▸ nat ▸ τ) τ) λ { (((Θ , n) , r′) , p) → S m r (((Θ , n) , r′) , p) ×
  ((r′ ≡ r) × ((join Γ Δ Θ , sucᵖ (joinᴺ m′ n) , p) ≡ y)) } }

------------------------------------------------------------------------
-- What a client observes: a number to its end, a pair in both fields

Val : Ty → Set
Val nat     = Nat
Val (σ ⊗ τ) = Val σ × Val τ

wholeᴺ : Nat → Natᵖ
wholeᴺ zero    = zeroᵖ
wholeᴺ (suc n) = sucᵖ (wholeᴺ n)

whole : (τ : Ty) → Val τ → Part τ
whole nat     n       = wholeᴺ n
whole (σ ⊗ τ) (a , b) = pairᵖ (whole σ a) (whole τ b)

infix 3 _yields_
_yields_ : ∀ {τ} → Exp ∅ τ → Val τ → Set
_yields_ {τ} e v = tt ⊢ e ⇓ (tt , whole τ v)
