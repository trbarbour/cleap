{-# OPTIONS --safe --cubical-compatible #-}

-- A key that is requested twice is one open key.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA22H.RepeatedTwice where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA22H.Index

accepted : count (start 2 (x , y , tt) []) ≡ 2
accepted = refl

refused : count (start 2 (x , x , tt) []) ≡ 2
refused = refl
