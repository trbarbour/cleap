{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13G, part 1. The specification. How much of a list an answer needs is itself
-- a list, with holes: a PART. This module says what the part is for each answer of each
-- observation, and in how many ways a source list yields a part. It names no tree, no
-- identity of a choice and no search, and imports nothing that does.
module CA13G.Source where

open import Kics.Base
open import Meaning.Demand using (Natᵖ; ⊥ᵖ; zeroᵖ; sucᵖ; wholeᴺ)

------------------------------------------------------------------------
-- Source lists. A choice or a failure may stand for the list itself (its spine), for a
-- head, inside a head, or for a tail.

infixr 1 _⁇ⁿ_ _⁇ˡ_
data Num : Set where
  zeroˢ : Num
  sucˢ  : Num → Num
  _⁇ⁿ_  : Num → Num → Num
  failⁿ : Num

data Lst : Set where
  nilˢ  : Lst
  consˢ : Num → Lst → Lst
  _⁇ˡ_  : Lst → Lst → Lst
  failˡ : Lst

------------------------------------------------------------------------
-- Parts. `hole` is a list that nobody looks at. `consᵖ ⊥ᵖ hole` is a cell of which only
-- the constructor is needed.

data Listᵖ : Set where
  hole  : Listᵖ
  nilᵖ  : Listᵖ
  consᵖ : Natᵖ → Listᵖ → Listᵖ

-- The part that is a complete list.
total : List Nat → Listᵖ
total []       = nilᵖ
total (x ∷ xs) = consᵖ (wholeᴺ x) (total xs)

------------------------------------------------------------------------
-- The observations: their answers, and the part that each answer needs

-- Which constructor is there?
data Shape : Set where
  empty cell : Shape

constructorᵖ : Shape → Listᵖ
constructorᵖ empty = nilᵖ
constructorᵖ cell  = consᵖ ⊥ᵖ hole

-- The first element, read to its end, if there is one.
firstᵖ : Maybe Nat → Listᵖ
firstᵖ nothing  = nilᵖ
firstᵖ (just x) = consᵖ (wholeᴺ x) hole

-- The first `n` elements. An answer has at most `n` of them, by its type. `nothing`
-- says that the list ended there. After `n` elements nobody asks whether it ends.
UpTo : Nat → Set
UpTo zero    = ⊤
UpTo (suc n) = Maybe (Nat × UpTo n)

prefixᵖ : (n : Nat) → UpTo n → Listᵖ
prefixᵖ zero    _              = hole
prefixᵖ (suc n) nothing        = nilᵖ
prefixᵖ (suc n) (just (x , r)) = consᵖ (wholeᴺ x) (prefixᵖ n r)

shown : (n : Nat) → UpTo n → List Nat
shown zero    _              = []
shown (suc n) nothing        = []
shown (suc n) (just (x , r)) = x ∷ shown n r

------------------------------------------------------------------------
-- The ways in which a source list yields a part. A hole is yielded in one way, whatever
-- stands there: also by a failure, and with no choice made. For anything else the
-- choices in the way count, each side for itself.

infix 3 _⇓ⁿ_ _⇓ˡ_
_⇓ⁿ_ : Num → Natᵖ → Set
_        ⇓ⁿ ⊥ᵖ     = ⊤
zeroˢ    ⇓ⁿ zeroᵖ  = ⊤
zeroˢ    ⇓ⁿ sucᵖ p = ⊥
sucˢ e   ⇓ⁿ zeroᵖ  = ⊥
sucˢ e   ⇓ⁿ sucᵖ p = e ⇓ⁿ p
(a ⁇ⁿ b) ⇓ⁿ zeroᵖ  = (a ⇓ⁿ zeroᵖ) ⊎ (b ⇓ⁿ zeroᵖ)
(a ⁇ⁿ b) ⇓ⁿ sucᵖ p = (a ⇓ⁿ sucᵖ p) ⊎ (b ⇓ⁿ sucᵖ p)
failⁿ    ⇓ⁿ zeroᵖ  = ⊥
failⁿ    ⇓ⁿ sucᵖ p = ⊥

_⇓ˡ_ : Lst → Listᵖ → Set
_         ⇓ˡ hole      = ⊤
nilˢ      ⇓ˡ nilᵖ      = ⊤
nilˢ      ⇓ˡ consᵖ p q = ⊥
consˢ h t ⇓ˡ nilᵖ      = ⊥
consˢ h t ⇓ˡ consᵖ p q = (h ⇓ⁿ p) × (t ⇓ˡ q)
(a ⁇ˡ b)  ⇓ˡ nilᵖ      = (a ⇓ˡ nilᵖ) ⊎ (b ⇓ˡ nilᵖ)
(a ⁇ˡ b)  ⇓ˡ consᵖ p q = (a ⇓ˡ consᵖ p q) ⊎ (b ⇓ˡ consᵖ p q)
failˡ     ⇓ˡ nilᵖ      = ⊥
failˡ     ⇓ˡ consᵖ p q = ⊥

-- What a derivation costs: the choices that it makes.
costⁿ : (e : Num) (p : Natᵖ) → e ⇓ⁿ p → Nat
costⁿ zeroˢ    ⊥ᵖ       d       = 0
costⁿ zeroˢ    zeroᵖ    d       = 0
costⁿ (sucˢ e) ⊥ᵖ       d       = 0
costⁿ (sucˢ e) (sucᵖ p) d       = costⁿ e p d
costⁿ (a ⁇ⁿ b) ⊥ᵖ       d       = 0
costⁿ (a ⁇ⁿ b) zeroᵖ    (inl d) = suc (costⁿ a zeroᵖ d)
costⁿ (a ⁇ⁿ b) zeroᵖ    (inr d) = suc (costⁿ b zeroᵖ d)
costⁿ (a ⁇ⁿ b) (sucᵖ p) (inl d) = suc (costⁿ a (sucᵖ p) d)
costⁿ (a ⁇ⁿ b) (sucᵖ p) (inr d) = suc (costⁿ b (sucᵖ p) d)
costⁿ failⁿ    ⊥ᵖ       d       = 0

costˡ : (e : Lst) (p : Listᵖ) → e ⇓ˡ p → Nat
costˡ nilˢ        hole        d       = 0
costˡ nilˢ        nilᵖ        d       = 0
costˡ (consˢ h t) hole        d       = 0
costˡ (consˢ h t) (consᵖ p q) (d , c) = costⁿ h p d + costˡ t q c
costˡ (a ⁇ˡ b)    hole        d       = 0
costˡ (a ⁇ˡ b)    nilᵖ        (inl d) = suc (costˡ a nilᵖ d)
costˡ (a ⁇ˡ b)    nilᵖ        (inr d) = suc (costˡ b nilᵖ d)
costˡ (a ⁇ˡ b)    (consᵖ p q) (inl d) = suc (costˡ a (consᵖ p q) d)
costˡ (a ⁇ˡ b)    (consᵖ p q) (inr d) = suc (costˡ b (consᵖ p q) d)
costˡ failˡ       hole        d       = 0

------------------------------------------------------------------------
-- Two uses of ONE evaluation need the least part that has both. `nothing`: they clash,
-- so no evaluation serves both.

both-parts : {A B C : Set} → (A → B → C) → Maybe A → Maybe B → Maybe C
both-parts f (just a) (just b) = just (f a b)
both-parts f _        _        = nothing

infixr 5 _⊔ⁿ_ _⊔ˡ_
_⊔ⁿ_ : Natᵖ → Natᵖ → Maybe Natᵖ
⊥ᵖ     ⊔ⁿ q      = just q
zeroᵖ  ⊔ⁿ ⊥ᵖ     = just zeroᵖ
zeroᵖ  ⊔ⁿ zeroᵖ  = just zeroᵖ
zeroᵖ  ⊔ⁿ sucᵖ q = nothing
sucᵖ p ⊔ⁿ ⊥ᵖ     = just (sucᵖ p)
sucᵖ p ⊔ⁿ zeroᵖ  = nothing
sucᵖ p ⊔ⁿ sucᵖ q = both-parts (λ r _ → sucᵖ r) (p ⊔ⁿ q) (just tt)

_⊔ˡ_ : Listᵖ → Listᵖ → Maybe Listᵖ
hole      ⊔ˡ q         = just q
nilᵖ      ⊔ˡ hole      = just nilᵖ
nilᵖ      ⊔ˡ nilᵖ      = just nilᵖ
nilᵖ      ⊔ˡ consᵖ _ _ = nothing
consᵖ a p ⊔ˡ hole      = just (consᵖ a p)
consᵖ a p ⊔ˡ nilᵖ      = nothing
consᵖ a p ⊔ˡ consᵖ b q = both-parts consᵖ (a ⊔ⁿ b) (p ⊔ˡ q)
