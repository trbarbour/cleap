{-# OPTIONS --safe --cubical-compatible #-}

-- The index of one position doesn't know the key of the second.
-- expect: UnequalTerms
-- because: nothing !=
module CA27D.PrefixAhead where

open import Kics.Base
open import CA11C.Compressed using (at)
open import CA14C.Program using (var)
open import CA20C.Controls using (y)
open import CA27D.Controls
open import CA27D.Index

accepted : at (prefix 2 3 [] xyx) y ≡ just (var p₁)
accepted = refl

refused : at (prefix 1 3 [] xyx) y ≡ just (var p₁)
refused = refl
