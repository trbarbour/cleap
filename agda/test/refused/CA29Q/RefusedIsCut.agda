{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29Q: a refused path is told as "cut". The search ends.
-- expect: UnequalTerms
-- because: CA15E.Prune.not-known != it-is cut
module CA29Q.RefusedIsCut where

open import Kics.Base
open import Kics.Runtime
open import CA15E.Prune using (it-is)
open import CA19F.Queries using (change-offer; bundle-offer)
open import CA27B.Controls using (three)
open import CA29Q.Proposal

accepted : snd (ask-quick 9 2 change-offer [] (three 9 2 1)) ≡ it-is cut
accepted = refl

refused : snd (ask-quick 9 3 bundle-offer [] (three 2 0 0)) ≡ it-is cut
refused = refl
