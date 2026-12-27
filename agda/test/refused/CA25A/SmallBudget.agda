{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25A: the theorem is asked for a budget of two constraints in a check. It is too
-- small for this query, whose hints can have four, and the verdict is really lost.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA25A.SmallBudget where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA20F.Judge using (it-is)
open import CA20F.Use using (all-draws; ask-quick)
open import CA25A.Controls using (given)
open import CA25A.Queries
open import CA25A.Right

accepted : snd (ask-quick 4 1 all-draws late-offer [] (given 2 2 2)) ≡ it-is cut
accepted = never-lost 4 1 late-offer [] (given 2 2 2) (budget tt tt) cut refl

wrong : snd (ask-quick 2 1 all-draws late-offer [] (given 1 2 2)) ≡ it-is cut
wrong = never-lost 2 1 late-offer [] (given 1 2 2) (budget tt tt) cut refl
