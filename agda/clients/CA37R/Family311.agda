{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37R, a closed case that takes seconds, so nothing imports it: family 311 of CA36R's held-out families. The five blocks that are named share nothing,
-- and no other five do. So the sum with fours is the number, 32, all tuples of five bits. But the verdict can't tell that.
module CA37R.Family311 where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA37E.Family311 using (family-311)
open import CA37R.Client using (budget)
open import CA37R.Controls

private
  with-direct : Nat → Seen
  with-direct d = count family-311 (budget 200 200 d ∷ [])

-- Here the lower limit is the number already. 63 direct solves of at most 2^8 - 8 - 1 = 247 show that no other tuple is there.
counted-after-all : (with-direct 0 ≡ seen (from-to 32 47) nothing 54 9 (just (open-with 32 47 0 ∷ [])))
                  × (with-direct 63 ≡ seen (from-to 32 32) nothing 54 9 (just (open-with 32 32 63 ∷ [])))
counted-after-all = refl , refl
