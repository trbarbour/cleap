{-# OPTIONS --safe --cubical-compatible #-}

-- The decisions of the place where the result was made are used at another place.
-- expect: UnequalTerms
-- because: 0 != 10 of type Nat
module CA13I.StaleState where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys
open import CA13I.Replay
open import CA13I.Cache
open import CA13I.Controls

accepted : replay new reads-c (traced 1 old coin) ≡ search 1 new (coin >>=ᵀ reads-c)
accepted = refl

refused : replay old reads-c (traced 1 old coin) ≡ search 1 new (coin >>=ᵀ reads-c)
refused = refl
