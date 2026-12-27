{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27A: the shorter list is claimed to know "cut" on the family, as CA19F does.
-- expect: UnequalTerms
-- because: unknown
module CA27A.KnownAnyway where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA15E.Prune using () renaming (it-is to told-is)
import CA19F.Package as Draws
open import CA20F.Judge using (it-is)
open import CA20F.Use using (all-draws; ask-quick)
open import CA25A.Controls using (given)
open import CA25A.Queries using (late-offer)

accepted : snd (Draws.ask-quick 3 1 late-offer [] (given 1 4 2)) ≡ told-is cut
accepted = refl

wrong : snd (ask-quick 3 1 all-draws late-offer [] (given 1 4 2)) ≡ it-is cut
wrong = refl
