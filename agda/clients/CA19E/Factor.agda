{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19E: the factors of `weight` come from CA18H's laws. An open bit is a fresh
-- unknown, so it is free and gives the factor 2. A defined bit is a fresh one with a
-- constraint that allows exactly one value above EVERY parent, so it gives the factor 1.
module CA19E.Factor where

open import Kics.Base
open import Kics.Bag using (trans; cong; subst)
open import CA13H.Language
open import CA13H.Store using (Form; Store; tell)
open import CA13H.Enumerate using (listed)
open import CA15C.Signature
open import CA15C.Booleans using (Atoms; sat?)
open import CA15C.Finite using (size; val-discrete)
open import CA15C.Aged using (aged; aged-counts; aged-lists)
open import CA18H.Lists using (_*_)
open import CA18H.Rows using (bits-free; both-bits; doubles)
open import CA18H.Counting Atoms aged using (values; told-factor)
open import CA19E.Count using (weight)

-- A definition, said as a constraint on the newest unknown
defines : {n : Nat} → Form n → Atom (suc n)
defines (p     , nothing) = inl tt is p
defines (false , just x)  = inl tt ≐ inr x
defines (true  , just x)  = inl tt ≢ inr x

-- Told to a store where the newest unknown is open, it becomes that definition.
told : (n : Nat) (σ : Store n) (f : Form n) → tell (suc n) (σ , nothing) (defines f) ≡ just (σ , just f)
told n σ (p     , nothing) = refl
told n σ (false , just x)  = refl
told n σ (true  , just x)  = refl

private
  -- Above any parent, one bit is allowed.
  one-allowed : (n : Nat) (f : Form n) (ρ : Val n) → size (values (bits-free Atom Sat) both-bits val-discrete n (λ ω → sat? (suc n) ω (defines f)) ρ) ≡ 1
  one-allowed n (true  , nothing) ρ = refl
  one-allowed n (false , nothing) ρ = refl
  one-allowed n (false , just x)  ρ with look n ρ x
  ... | true  = refl
  ... | false = refl
  one-allowed n (true  , just x)  ρ with look n ρ x
  ... | true  = refl
  ... | false = refl

  times-one : (a : Nat) → a * 1 ≡ a
  times-one zero    = refl
  times-one (suc a) = cong suc (times-one a)

-- So `weight` is the number of members of the store. It is not read off a list.
weight-counts : (n : Nat) (σ : Store n) → Counts Atoms aged n (just σ) (weight n σ)
weight-counts zero    σ             = snd (aged-counts zero (just σ))
weight-counts (suc n) (σ , nothing) = doubles Atom Sat aged n (just σ) (weight-counts n σ)
weight-counts (suc n) (σ , just f)  = subst (Counts Atoms aged (suc n) (just (σ , just f))) (times-one (weight n σ))
  (subst (λ τ → Counts Atoms aged (suc n) τ (weight n σ * 1)) (told n σ f)
    (told-factor (bits-free Atom Sat) both-bits val-discrete n (just σ) (defines f) (λ ω → sat? (suc n) ω (defines f)) (λ ρ _ → one-allowed n f ρ) (weight-counts n σ)))

-- The store read out has each member once, so this is its length.
listed-weight : (n : Nat) (σ : Store n) → size (listed n σ) ≡ weight n σ
listed-weight n σ = let xs , l , o , _ = snd (aged-counts n (just σ)) in
  one-number Atoms aged n (just σ) (xs , l , o , refl) (weight-counts n σ)
