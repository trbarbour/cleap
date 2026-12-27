{-# OPTIONS --safe --cubical-compatible #-}

-- Counting may stop only once the rows pass k, not when they reach it, since ranks start at zero. The first side has one row, number 0. Row 1 is the first one of the other side.
-- expect: UnequalTerms
-- because: stopped-early 1 (x , tt) 1 []
module CA29H.StopAtRank where

open import Kics.Base
open import Kics.Runtime using (ret ; choice)
open import CA20C.Controls using (x)
open import CA29H.Bounded
open import CA29H.Controls

accepted : stopped-early 1 (x , tt) 1 [] (choice x (ret 1) (ret 2)) 0 ≡ one-shot bounded bounded 1 (x , tt) 1 [] (choice x (ret 1) (ret 2)) 0
accepted = refl

refused : stopped-early 1 (x , tt) 1 [] (choice x (ret 1) (ret 2)) 1 ≡ one-shot bounded bounded 1 (x , tt) 1 [] (choice x (ret 1) (ret 2)) 1
refused = refl
