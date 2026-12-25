{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13H: a private language of finitely many Boolean unknowns. A constraint
-- binds an unknown to a bit, or says that two unknowns are equal or different. What
-- it means is said here by total valuations alone, before there is any store.
module CA13H.Language where

open import Kics.Base

-- The unknowns of a context of size `n`. The newest one is `inl tt`. By recursion, so
-- that no indexed family is matched on.
Var : Nat → Set
Var zero    = ⊥
Var (suc n) = ⊤ ⊎ Var n

-- A total valuation: a bit for each unknown, the newest last.
Val : Nat → Set
Val zero    = ⊤
Val (suc n) = Val n × Bool

look : (n : Nat) → Val n → Var n → Bool
look (suc n) (ρ , b) (inl _) = b
look (suc n) (ρ , b) (inr x) = look n ρ x

infix 6 _is_ _≐_ _≢_
data Atom (n : Nat) : Set where
  _is_ : Var n → Bool  → Atom n
  _≐_  : Var n → Var n → Atom n
  _≢_  : Var n → Var n → Atom n

Sat : (n : Nat) → Val n → Atom n → Set
Sat n ρ (x is b) = look n ρ x ≡ b
Sat n ρ (x ≐ y)  = look n ρ x ≡ look n ρ y
Sat n ρ (x ≢ y)  = look n ρ x ≡ look n ρ y → ⊥

-- A problem is a list of constraints that hold together.
Problem : Nat → Set
Problem n = List (Atom n)

All : (n : Nat) → Val n → Problem n → Set
All n ρ []       = ⊤
All n ρ (c ∷ cs) = Sat n ρ c × All n ρ cs

infix 3 _⇔_
_⇔_ : Set → Set → Set
P ⇔ Q = (P → Q) × (Q → P)
