{-# OPTIONS --safe --cubical-compatible #-}

-- A program that was refused for a large number, offered as one that wants more steps. One without an end does.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA37O.TooLargeAsUndecided where

open import Kics.Base
open import CA36O.Language using (for-ever)
open import CA37O.Bounded
open import CA37O.Controls

wants : Called → Bool
wants (undecided _) = true
wants _             = false

wants-more : wants (one-call 1 for-ever 9) ≡ true
wants-more = refl

refused : wants (one-call 0 for-ever 9) ≡ true
refused = refl
