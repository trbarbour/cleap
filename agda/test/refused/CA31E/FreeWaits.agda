{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31E: a client can't wait with a question that is free. One of the two blocks is empty,
-- so the answer is known.
-- expect: UnequalTerms
-- because: false != true
module CA31E.FreeWaits where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA27F.Union using (joint ; tuples)
open import CA29D.Controls using (none ; x-true ; h-true)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (pair ; open-question)
open import CA31E.Resume
module Y = Client joint tuples ((tt , x-true) , h-true) (each tuples ((tt , x-true) , h-true)) (unasked (each tuples ((tt , x-true) , h-true))) nothing

accepted : Y.Client
accepted = Y.waiting (fresh (each tuples ((tt , x-true) , h-true))) (from-to 2 4) nothing (pair (inl tt) (inr (inl tt))) [] [] refl refl

module N = Client joint tuples ((tt , none) , h-true) (each tuples ((tt , none) , h-true)) (unasked (each tuples ((tt , none) , h-true))) nothing

wrong : N.Client
wrong = N.waiting (fresh (each tuples ((tt , none) , h-true))) (from-to 0 2) nothing (pair (inl tt) (inr (inl tt))) [] [] refl refl
