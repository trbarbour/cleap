{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28B: the installed client is claimed to know the status at the first budget that
-- loses it.
-- expect: UnequalTerms
-- because: not-known
module CA28B.StillKnown where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA15E.Prune using (it-is)
open import CA19F.Client using (ask-quick)
open import CA25A.Controls using (given)
open import CA25A.Queries using (late-offer)

accepted : snd (ask-quick 2 1 late-offer [] (given 1 2 2)) ≡ it-is cut
accepted = refl

wrong : snd (ask-quick 3 1 late-offer [] (given 1 2 2)) ≡ it-is cut
wrong = refl
