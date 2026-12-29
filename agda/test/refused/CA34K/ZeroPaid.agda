{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34K: without the zeros the four pairs of parallel planes are paid. With them they aren't.
-- expect: UnequalTerms
-- because: 21 != 17 of type Nat
module CA34K.ZeroPaid where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA32R.Controls using (no-zeros)
open import CA33D.Controls using (planes ; directions)
open import CA34K.Controls

accepted : size (pays-for planes parallel directions (35 ∷ [])) ≡ 17
accepted = refl

refused : size (pays-for planes no-zeros directions (35 ∷ [])) ≡ 17
refused = refl
