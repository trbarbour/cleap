{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31D: of three bits, each block says that one is 1. One tuple is in all three. A solved
-- triple with a number that is too low is right for CA30R's ledger, which uses it for the lower
-- limit. For the new upper limit it isn't sound.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA31D.LowTriple where

open import Kics.Base
open import CA30R.Right using () renaming (module OfBlocks to Old)
open import CA31D.Controls using (bits)
open import CA31D.Right using (module OfBlocks)

still-right : Old.Sure bits (inr (inl tt)) (inl tt) ((inr (inr (inl tt)) , 0) ∷ [])
still-right = tt , tt

accepted : OfBlocks.Above bits (inr (inl tt)) (inl tt) ((inr (inr (inl tt)) , 1) ∷ [])
accepted = tt , tt

refused : OfBlocks.Above bits (inr (inl tt)) (inl tt) ((inr (inr (inl tt)) , 0) ∷ [])
refused = tt , tt
