{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31H: a chunk with a miss isn't the last one. Row 9 doesn't exist, and row 0 is asked for
-- in the next chunk. If the miss comes last, stopping there changes nothing.
-- expect: UnequalTerms
-- because: [] !=
module CA31H.MissIsEnd where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA27P.Controls using (turns)
open import CA31H.Controls

accepted : until-miss 2 (x , y , tt) [] 2 turns ((0 , []) ∷ (9 , []) ∷ []) ≡ cut-asked 2 (x , y , tt) [] 2 turns ((0 , []) ∷ (9 , []) ∷ [])
accepted = refl

refused : until-miss 2 (x , y , tt) [] 2 turns ((9 , []) ∷ (0 , []) ∷ []) ≡ cut-asked 2 (x , y , tt) [] 2 turns ((9 , []) ∷ (0 , []) ∷ [])
refused = refl
