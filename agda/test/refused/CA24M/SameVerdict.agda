{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24M: the quick verdicts of CA19F and CA20F are taken to be equal, as the settled
-- outcomes are. With fuel for the six keys of the sum only one of them knows the status.
-- expect: UnequalTerms
-- because: CA20F.Judge.Verdict.unknown CA20F.Judge.Why.too-little-fuel !=
module CA24M.SameVerdict where

open import Kics.Base
open import CA19F.Queries using (wider-offer)
open import CA20F.Controls using (four)
open import CA20F.Use using (the-sum's)
open import CA24M.Settle

accepted : ask-of 99 6 as-19F wider-offer [] (four 4 3 4 2) ≡ ask-of 99 6 (as-20F the-sum's) wider-offer [] (four 4 3 4 2)
accepted = refl

wrong : snd (ask-quick-of 99 6 as-19F wider-offer [] (four 4 3 4 2)) ≡ snd (ask-quick-of 99 6 (as-20F the-sum's) wider-offer [] (four 4 3 4 2))
wrong = refl
