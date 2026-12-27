{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26O: CA23Q's shorter list, with the sum's keys as evidence, is claimed to keep a
-- status that CA19F knows. It takes one key more.
-- expect: UnequalTerms
-- because: unknown
module CA26O.ShortKeepsToo where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA20F.Judge using (it-is)
open import CA20F.Use using (the-sum's)
open import CA23Q.Use using (ask-quick-one)
open import CA25A.Queries using (late-offer)
open import CA26O.Controls using (three; neither)
open import CA26O.Use

accepted : snd (ask-quick-led 2 1 neither the-sum's late-offer [] (three 1 2 2)) ≡ it-is cut
accepted = refl

wrong : snd (ask-quick-one 2 1 neither the-sum's late-offer [] (three 1 2 2)) ≡ it-is cut
wrong = refl
