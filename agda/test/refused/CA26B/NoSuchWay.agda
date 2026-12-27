{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26B: the condition is claimed for the evidence of all draws, though no way meets the
-- key of the unused draw.
-- expect: UnequalTerms
-- because: ⊤ !=
module CA26B.NoSuchWay where

open import Kics.Base
open import CA19F.Package using (route; tree)
open import CA20F.Use using (all-draws; the-sum's)
open import CA26B.Controls using (of; straight)
open import CA26B.Queries
open import CA26B.Right

accepted : OneWay (straight 5) the-sum's (route spare-offer [] (of 5)) (tree spare-offer [] (of 5))
accepted = tt

wrong : OneWay (straight 5) all-draws (route spare-offer [] (of 5)) (tree spare-offer [] (of 5))
wrong = tt
