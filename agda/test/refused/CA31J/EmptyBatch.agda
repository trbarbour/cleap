{-# OPTIONS --safe --cubical-compatible #-}

-- A batch without a demand lets another code through, as demands do that are checked one by one.
-- expect: UnequalTerms
-- because: nothing != just
module CA31J.EmptyBatch where

open import Kics.Base
open import CA31J.Controls

accepted : one-by-one-at deep-code other-code [] ≡ just []
accepted = refl

refused : desk deep-code other-code [] ≡ just _
refused = refl
