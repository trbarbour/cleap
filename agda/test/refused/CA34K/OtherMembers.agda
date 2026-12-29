{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34K: the key keeps apart a pair and a triple that names one of its members twice.
-- expect: UnequalTerms
-- because: inr (inl tt) ∷ [] != [] of type List (Var 2)
module CA34K.OtherMembers where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA30R.Spend using (pair ; triple)
open import CA34K.Key

a b : Var 2
a = inr (inl tt)
b = inl tt

accepted : key (triple a b a) ≡ key (triple a a b)
accepted = refl

refused : key (triple a b a) ≡ key (pair b a)
refused = refl
