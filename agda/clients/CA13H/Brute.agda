{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13H: the enumerator that the store is compared with. It lists all 2ⁿ
-- valuations and keeps those that pass each constraint. It imports the language and
-- not the store.
module CA13H.Brute where

open import Kics.Base
open import Kics.Bag using (each)
open import CA13H.Language

same : Bool → Bool → Bool
same true  b     = b
same false true  = false
same false false = true

flip : Bool → Bool
flip true  = false
flip false = true

passes : (n : Nat) → Atom n → Val n → Bool
passes n (x is b) ρ = same (look n ρ x) b
passes n (x ≐ y)  ρ = same (look n ρ x) (look n ρ y)
passes n (x ≢ y)  ρ = flip (same (look n ρ x) (look n ρ y))

passes-all : (n : Nat) → Problem n → Val n → Bool
passes-all n []       ρ = true
passes-all n (c ∷ cs) ρ = passes n c ρ && passes-all n cs ρ

both-bits : {A : Set} → A → List (A × Bool)
both-bits ρ = (ρ , false) ∷ (ρ , true) ∷ []

every : (n : Nat) → List (Val n)
every zero    = tt ∷ []
every (suc n) = each (every n) both-bits

put : {A : Set} → Bool → A → List A → List A
put true  x xs = x ∷ xs
put false x xs = xs

sift : {A : Set} → (A → Bool) → List A → List A
sift P []       = []
sift P (x ∷ xs) = put (P x) x (sift P xs)

brute : (n : Nat) → Problem n → List (Val n)
brute n cs = sift (passes-all n cs) (every n)
