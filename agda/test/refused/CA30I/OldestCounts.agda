{-# OPTIONS --safe --cubical-compatible #-}

-- A name was decided twice. The newest decision counts and not the oldest.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA30I.OldestCounts where

open import Kics.Base
open import CA11C.Compressed using (at)
open import CA29C.Controls using (one)
open import CA30I.Controls
open import CA30I.Known

accepted : at (known shadowed) one ≡ just false
accepted = refl

refused : at (known shadowed) one ≡ just true
refused = refl
