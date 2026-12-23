{-# OPTIONS --safe --cubical-compatible #-}

-- The few standard definitions the pilot needs. Only builtins are imported, so
-- the same text is checked in every mode (REPORT-CA1, "two routes").
module Kics.Base where

open import Agda.Builtin.Bool public
open import Agda.Builtin.Equality public
open import Agda.Builtin.List public
open import Agda.Builtin.Maybe public
open import Agda.Builtin.Nat public using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma public
open import Agda.Builtin.Unit public

infixr 5 _++_
infixr 4 _×_
infixr 3 _⊎_
infixr 6 _&&_
infixr 5 _||_

data ⊥ : Set where

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

_×_ : Set → Set → Set
A × B = Σ A λ _ → B

⊥-elim : {A : Set} → ⊥ → A
⊥-elim ()

_&&_ _||_ : Bool → Bool → Bool
true  && b = b
false && _ = false
true  || _ = true
false || b = b

_++_ : {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- Membership, by recursion on the list, so no indexed family is matched on.
infix 4 _∈_
_∈_ : {A : Set} → A → List A → Set
v ∈ []       = ⊥
v ∈ (w ∷ ws) = (w ≡ v) ⊎ (v ∈ ws)

∈-++ˡ : {A : Set} {v : A} (xs : List A) {ys : List A} → v ∈ xs → v ∈ (xs ++ ys)
∈-++ˡ (x ∷ xs) (inl p) = inl p
∈-++ˡ (x ∷ xs) (inr m) = inr (∈-++ˡ xs m)

∈-++ʳ : {A : Set} {v : A} (xs : List A) {ys : List A} → v ∈ ys → v ∈ (xs ++ ys)
∈-++ʳ []       m = m
∈-++ʳ (x ∷ xs) m = inr (∈-++ʳ xs m)

∈-++⁻ : {A : Set} {v : A} (xs : List A) {ys : List A} → v ∈ (xs ++ ys) → (v ∈ xs) ⊎ (v ∈ ys)
∈-++⁻ []       m = inr m
∈-++⁻ (x ∷ xs) (inl p) = inl (inl p)
∈-++⁻ (x ∷ xs) (inr m) with ∈-++⁻ xs m
... | inl l = inl (inr l)
... | inr r = inr r
