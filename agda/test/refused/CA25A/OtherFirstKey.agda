{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25A: the theorem is asked for a query whose two lists begin with different keys,
-- as if they began with the same one. Its verdict is really lost (`Controls.loses-two`).
-- expect: UnequalTerms
-- because: [] != (true ∷ []) of type (List Bool)
module CA25A.OtherFirstKey where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA20F.Judge using (it-is)
open import CA20F.Use using (all-draws; ask-quick)
open import CA25A.Controls using (given)
open import CA25A.Queries
open import CA25A.Right


accepted : snd (ask-quick 2 1 all-draws early-offer [] (given 2 2 2)) ≡ it-is cut
accepted = never-lost 2 1 early-offer [] (given 2 2 2) (same-first refl) cut refl

wrong : snd (ask-quick 2 1 all-draws late-offer [] (given 1 2 2)) ≡ it-is cut
wrong = never-lost 2 1 late-offer [] (given 1 2 2) (same-first refl) cut refl
