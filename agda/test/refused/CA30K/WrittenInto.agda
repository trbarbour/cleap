{-# OPTIONS --safe --cubical-compatible #-}

-- A longer index is written into the entry that another session shares: one identity then stands for five places and for three. In the pool of this step the old one stands for three only.
-- expect: UnequalTerms
-- because: 5 != 3 of type Nat
module CA30K.WrittenInto where

open import Kics.Base
open import CA30K.Controls using (shared-by-two ; written-into ; under)
open import CA30K.Pool

first : List Nat → Nat
first []      = 0
first (n ∷ _) = n

accepted : first (under 0 (snd (told keep-all (lookup 1 5) shared-by-two))) ≡ 3
accepted = refl

refused : first (under 0 (written-into 5 shared-by-two)) ≡ 3
refused = refl
