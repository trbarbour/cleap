{-# OPTIONS --safe --cubical-compatible #-}

-- The way by the search needs the proof that the request covers the plan. Here only y is requested, and the plan also draws x, so the search finds paths that belong to no single row, and its answers differ. If x is requested too, they are the same.
-- expect: UnequalTerms
-- because: unchecked 1 (y , tt) [] 2 turns
module CA30T.Unchecked where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA27P.Controls using (turns)
open import CA30T.Controls
open import CA30T.Switch

accepted : unchecked 2 (x , y , tt) [] 2 turns (1 ∷ []) ≡ answers 2 (x , y , tt) [] 2 turns one-by-one (1 ∷ [])
accepted = refl

refused : unchecked 1 (y , tt) [] 2 turns (1 ∷ []) ≡ answers 1 (y , tt) [] 2 turns one-by-one (1 ∷ [])
refused = refl
