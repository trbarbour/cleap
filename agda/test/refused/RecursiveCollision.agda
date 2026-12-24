{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: true ∷ left [] != [] of type
-- This file is refused with the generator as it is. scripts/check.sh also checks it
-- with another fault inside the generator than that of SharedSupply.agda: a call is
-- given the supply of the whole clause, so that each step of `upTo` makes its
-- choice with the same identity as the step before. There it must be accepted. The
-- source is the same in both, and its meaning refutes the translation.
module RecursiveCollision where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Correct using (closed-correct)
open import Link.Translate using (Region; Tr)
open import Meaning.Demand using (∅; nat; _yields_)
open import Meaning.Answers using (results≅)
open import Search.Certificate using (Translation)
open import Search.Programs
open import Search.Sources

-- Two successive choices have one identity.
same-identity : Σ ID λ i → tree (up-to 2) ≡ choice i (ret 2) (choice i (ret 1) (ret 0))
same-identity = left [] , refl

-- So the search is exhausted without 1: going right once decides the next choice.
one-lost : result (up-to 2) 2 ≡ outcome (2 ∷ 0 ∷ []) exhausted
one-lost = refl

not-there : 1 ∈ answers (result (up-to 2) 2) → ⊥
not-there (inl ())
not-there (inr (inl ()))
not-there (inr (inr ()))

-- The source does yield 1.
one-in-source : _yields_ {nat} (upToCall 2) 1
one-in-source = to (results≅ (upToCall 2) 1) (inr (inl refl))

no-translation : Translation {nat} (upToCall 2) (tree (up-to 2)) → ⊥
no-translation t = not-there (from (exact 2 [] (tree (up-to 2)) tt) (to (t 1) one-in-source))

-- Nor is there a certificate of the rules, whatever regions it names.
no-rules : (A : Region) → Tr ∅ nat (upToCall 2) (λ _ → program (up-to 2) []) A → ⊥
no-rules A t = no-translation (closed-correct (program (up-to 2)) t)
