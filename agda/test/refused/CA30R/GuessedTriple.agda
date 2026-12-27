{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30R: each two of the three blocks share one tuple, and no tuple is in all three. The
-- number of a pair isn't certain for the triple, so a ledger with it isn't right.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA30R.GuessedTriple where

open import Kics.Base
open import CA29D.Controls using (three ; x-true ; h-true ; unlike)
open import CA30R.Right using (module OfBlocks)

accepted : OfBlocks.Sure (three x-true h-true unlike) (inr (inl tt)) (inl tt) ((inr (inr (inl tt)) , 0) ∷ [])
accepted = tt , tt

wrong : OfBlocks.Sure (three x-true h-true unlike) (inr (inl tt)) (inl tt) ((inr (inr (inl tt)) , 1) ∷ [])
wrong = tt , tt
