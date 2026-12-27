{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26B: with a budget of two or more, and the sum's keys as evidence, what CA19F knows
-- to be exhausted is claimed to stay known.
-- expect: UnequalTerms
-- because: unknown
module CA26B.LargerBudget where

open import Kics.Base
open import Kics.Runtime using (exhausted)
open import CA15E.Prune using () renaming (it-is to told-is)
open import CA19F.Package using () renaming (ask-quick to ask-landed)
open import CA20F.Judge using (it-is)
open import CA20F.Use using (the-sum's; ask-quick)
open import CA26B.Controls using (of)
open import CA26B.Queries

accepted : (snd (ask-landed 2 6 fork-offer [] (of 5)) ≡ told-is exhausted) × (snd (ask-quick 2 7 the-sum's fork-offer [] (of 5)) ≡ it-is exhausted)
accepted = refl , refl

wrong : snd (ask-quick 2 6 the-sum's fork-offer [] (of 5)) ≡ it-is exhausted
wrong = refl
