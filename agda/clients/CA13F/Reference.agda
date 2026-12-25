{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13F, the expected observations: the two queries by arithmetic on numbers. There is
-- no choice, no tree, no place and no binder of the source language, and only the study's
-- lists and numbers are imported. A pair has a price, the number of open choices that lead
-- to it, and is there if the fuel covers it.
module CA13F.Reference where

open import Kics.Base

-- What a client sees: the pairs in their order, and whether the search ended by itself.
Seen : Set
Seen = List (Nat × Nat) × Bool

infix 5 _≤?_ _=?_
_≤?_ _=?_ : Nat → Nat → Bool
zero  ≤? n     = true
suc m ≤? zero  = false
suc m ≤? suc n = m ≤? n
zero  =? zero  = true
suc m =? suc n = m =? n
_     =? _     = false

-- The numbers up to m, the largest first
down : Nat → List Nat
down zero    = zero ∷ []
down (suc m) = suc m ∷ down m

each : {A B : Set} → List A → (A → List B) → List B
each []       f = []
each (x ∷ xs) f = f x ++ each xs f

only : {A : Set} → Bool → List A → List A
only true  xs = xs
only false xs = []

all : {A : Set} → List A → (A → Bool) → Bool
all []       p = true
all (x ∷ xs) p = p x && all xs p

-- `upTo m` offers m first and asks a question before each number but the last, which is 0.
price : (bound drawn : Nat) → Nat
price zero    _       = zero
price (suc m) drawn = if suc m =? drawn then 1 else suc (price m drawn)
  where
  if_then_else_ : Bool → Nat → Nat → Nat
  if true  then a else b = a
  if false then a else b = b

change-seen redrawn-seen : (t b c fuel : Nat) → Seen
change-seen t b c fuel =
    (each (down b) λ x → each (down c) λ y →
       only ((x + (y + y) =? t) && (price b x + price c y ≤? fuel)) ((x , y) ∷ []))
  , (b + c ≤? fuel)
-- The number g that the guard tests is drawn first, then y; x is drawn if those two pay.
redrawn-seen t b c fuel =
    (each (down b) λ g → each (down c) λ y → only (g + (y + y) =? t) (each (down b) λ x →
       only ((price b g + price c y) + price b x ≤? fuel) ((x , y) ∷ [])))
  , ((b + c ≤? fuel) && all (down b) λ g → all (down c) λ y → pays g y ⇒ ((price b g + price c y) + b ≤? fuel))
  where
  pays : Nat → Nat → Bool
  pays g y = g + (y + y) =? t
  _⇒_ : Bool → Bool → Bool
  true  ⇒ q = q
  false ⇒ q = true
