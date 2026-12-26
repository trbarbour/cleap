{-# OPTIONS --safe --cubical-compatible #-}

-- New answers behind the old ones are in another order than those of a fresh search.
-- expect: UnequalTerms
-- because: 3 != 1 of type Nat
module CA20D.AtTheEnd where

open import Kics.Base
open import Kics.Runtime
open import CA18D.Word using (length)
open import CA19B.Plan
open import CA19B.Words using (stopped)
open import CA20D.Account
open import CA20D.Controls

accepted : answers (told-by (resume-all 1 (from-start 1 late-left))) ≡ answers (search 2 [] (tree late-left))
accepted = refl

refused : answers (told-by (behind-all 1 (from-start 1 late-left))) ≡ answers (search 2 [] (tree late-left))
refused = refl
