{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36D, two closed cases with eight blocks, which take longer to check. No other module imports this one. In both families four blocks lie on each side,
-- and only solves tell the sides. The credit is more than enough, and there is a budget for probes that isn't used.
module CA36D.Sides where

open import Kics.Base
open import CA13H.Language using (_is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (from-to)
open import CA36D.Controls
open Five

-- Four blocks on one side share too much, so nothing tells their number. The four on the other side are settled.
one-open : Family (Block 5) 8
one-open = ((((((((tt , here (x ≢ y ∷ [])) , there (y is true ∷ [])) , here (z is false ∷ [])) , here (y is true ∷ [])) , there (x is false ∷ [])) , there (y ≐ z ∷ [])) , there (z ≢ x ∷ [])) , here (z ≐ y ∷ []))

-- Each side is settled alone. Together the client's limits stay 2 apart.
both-settled : Family (Block 5) 8
both-settled = ((((((((tt , here (y is true ∷ [])) , there (z is true ∷ [])) , there (y is true ∷ [])) , here (y is true ∷ [])) , there (y ≐ x ∷ [])) , there (x is false ∷ [])) , here (z is false ∷ x is false ∷ [])) , here (x is false ∷ []))

numbers : (by-table one-open ≡ 28) × (by-table both-settled ≡ 26)
numbers = refl , refl

open-on-one-side : With.after one-open 9 (99 ∷ []) ≡ seen (from-to 26 30) (from-to 28 30) 63 ((7 ∷ 3 ∷ 2 ∷ 0 ∷ [] , from-to 14 14) ∷ (6 ∷ 5 ∷ 4 ∷ 1 ∷ [] , from-to 14 16) ∷ [])
open-on-one-side = refl

known-by-region : With.after both-settled 9 (99 ∷ []) ≡ seen (from-to 24 26) (from-to 26 26) 68 ((7 ∷ 6 ∷ 3 ∷ 0 ∷ [] , from-to 12 12) ∷ (5 ∷ 4 ∷ 2 ∷ 1 ∷ [] , from-to 14 14) ∷ [])
known-by-region = refl
