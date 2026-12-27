{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25A: CA20F's user is claimed to have CA19F's verdict for every fuel. That holds
-- with one key more.
-- expect: UnequalTerms
-- because: Told.not-known !=
module CA25A.ShortIsSame where

open import Kics.Base
open import CA19F.Package using () renaming (ask-quick to ask-landed)
open import CA20F.Use using (all-draws; ask-quick)
open import CA25A.Controls using (given)
open import CA25A.Queries
open import CA25A.Right
open import CA25A.Use using (ask-safe)

accepted : without-reason 2 1 (ask-safe 2 1 all-draws late-offer [] (given 1 2 2)) ≡ ask-landed 2 1 late-offer [] (given 1 2 2)
accepted = refl

wrong : without-reason 2 1 (ask-quick 2 1 all-draws late-offer [] (given 1 2 2)) ≡ ask-landed 2 1 late-offer [] (given 1 2 2)
wrong = refl
