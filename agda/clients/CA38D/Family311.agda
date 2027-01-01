{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38D, a closed case that takes seconds, so nothing imports it: family 311 of CA36R's held-out families. It shows five bits, and its union has all 32
-- rows. CA37R's sum leaves 32 to 47, and then 63 direct solves show that no other row is there.
module CA38D.Family311 where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA37E.Family311 using (family-311)
open import CA38D.Client using (budget)
open import CA38D.Controls

-- With the cap the count ends at 32, and nothing is counted directly. It ends with the eighth four, so the ninth one isn't paid either.
without-direct : (count-without family-311 (budget 200 200 0 ∷ []) ≡ seen (from-to 32 47) nothing 54 9 (just (open-with 32 47 0 ∷ [])))
               × ((count family-311 (budget 200 8 99 ∷ []) ≡ seen (from-to 32 32) nothing 54 8 nothing)
               × (count family-311 (budget 200 7 99 ∷ []) ≡ seen (from-to 31 32) nothing 54 7 nothing))
without-direct = refl , refl , refl

-- If CA37R has changed to direct counting already, the cap ends it in the next turn. The budget of 99 isn't touched.
taken-over : seen-of (taking-over family-311 (budget 200 200 0 ∷ []) (budget 200 200 99 ∷ [])) ≡ seen (from-to 32 32) nothing 54 9 (just (open-with 32 47 0 ∷ []))
taken-over = refl
