{-# OPTIONS --safe --cubical-compatible #-}

-- A value put above others must leave them there.
-- expect: UnequalTerms
-- because: nothing != just false
module CA12I.ForgottenBelow where

open import Kics.Base
open import CA10D.Trie
open import CA10D.Controls using (short; long)
open import CA12I.Descent
open import CA12I.Controls

kept : at (made (descend short passed-by) true) long ≡ just false
kept = refl

forgotten : at (made (changed shallow (descend short passed-by)) true) long ≡ just false
forgotten = refl
