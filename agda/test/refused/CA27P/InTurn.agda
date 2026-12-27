{-# OPTIONS --safe --cubical-compatible #-}

-- The blocks may not be numbered one after the other: the plan splits on y, and in the request x comes first. So the row 01 of the second block stands between two rows of the first. If y is requested first, the blocks do follow each other.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA27P.InTurn where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA27P.Controls

accepted : turned (y , x , tt) 1 ≡ plan-row 2 (y , x , tt) [] 2 turns 1
accepted = refl

refused : turned (x , y , tt) 1 ≡ plan-row 2 (x , y , tt) [] 2 turns 1
refused = refl
