{-# OPTIONS --safe --cubical-compatible #-}

-- The counts must be capped at k + 1. Capped at k, a first side with exactly k rows looks like one with more. Here it has two rows, and row 1 is one of them, but a cap of 1 says that it has only one. Row 2 is on the other side, and a cap of 2 still tells so.
-- expect: UnequalTerms
-- because: capped-at-rank 2 (x , y , tt) 1 []
module CA29H.CapAtRank where

open import Kics.Base
open import Kics.Runtime using (ret ; choice)
open import CA20C.Controls using (x ; y)
open import CA29H.Bounded
open import CA29H.Controls

accepted : capped-at-rank 2 (x , y , tt) 1 [] (choice x (ret 1) (ret 2)) 2 ≡ one-shot bounded bounded 2 (x , y , tt) 1 [] (choice x (ret 1) (ret 2)) 2
accepted = refl

refused : capped-at-rank 2 (x , y , tt) 1 [] (choice x (ret 1) (ret 2)) 1 ≡ one-shot bounded bounded 2 (x , y , tt) 1 [] (choice x (ret 1) (ret 2)) 1
refused = refl
