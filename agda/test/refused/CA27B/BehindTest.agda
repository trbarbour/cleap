{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27B: CA19F is claimed to know that a search ends although one draw is read only
-- behind the test, and no path gets there.
-- expect: UnequalTerms
-- because: not-known
module CA27B.BehindTest where

open import Kics.Base
open import Kics.Runtime using (exhausted)
open import CA15E.Prune using () renaming (it-is to told-is)
open import CA19F.Package using (ask-quick)
open import CA19F.Queries using (change-offer)
open import CA25A.Queries using (shown-offer)
open import CA27B.Controls using (three)

accepted : snd (ask-quick 9 2 change-offer [] (three 9 1 1)) ≡ told-is exhausted
accepted = refl

wrong : snd (ask-quick 9 2 shown-offer [] (three 1 1 2)) ≡ told-is exhausted
wrong = refl
