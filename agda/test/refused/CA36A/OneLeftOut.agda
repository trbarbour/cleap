{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36A: the refusal's entry for the first exclusion is taken for another exclusion.
-- expect: UnequalTerms
-- because: u != m of type Nat
module CA36A.OneLeftOut where

open import Kics.Base
open import CA35B.Language
open import CA36A.Select

accepted : (r : Request) (b u v m n : Nat) → Refusal (not-both u v ∷ not-both m n ∷ r) b → No-names (meant (without m n (not-both u v ∷ not-both m n ∷ r))) b
accepted r b u v m n h = no-guard h m n (inr (inl refl))

refused : (r : Request) (b u v m n : Nat) → Refusal (not-both u v ∷ not-both m n ∷ r) b → No-names (meant (without m n (not-both u v ∷ not-both m n ∷ r))) b
refused r b u v m n h = no-guard h m n (inl refl)
