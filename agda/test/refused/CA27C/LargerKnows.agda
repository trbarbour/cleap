{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27C: a larger budget is claimed to know what a smaller one knows.
-- expect: UnequalTerms
-- because: not-known
module CA27C.LargerKnows where

open import Kics.Base
open import Kics.Runtime using (exhausted)
open import CA15E.Prune using (it-is)
open import CA27C.Controls using (module Wider)

accepted : Wider.told-by 1 ≡ it-is exhausted
accepted = refl

wrong : Wider.told-by 2 ≡ it-is exhausted
wrong = refl
