{-# OPTIONS --safe --cubical-compatible #-}

-- A path must keep the tries that hang beside it.
-- expect: UnequalTerms
-- because: nothing != just true
module CA12I.ForgottenBeside where

open import Kics.Base
open import CA10D.Trie
open import CA10D.Controls using (short)
open import CA12I.Descent
open import CA12I.Controls

kept : at (made (descend short (put other true leaf)) false) other ≡ just true
kept = refl

forgotten : at (made (changed forgetful (descend short (put other true leaf))) false) other ≡ just true
forgotten = refl
