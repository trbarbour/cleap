{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31H: row 3 is asked for twice, at the end of one chunk and the start of the next. Each
-- place gets its reply. If both are in one chunk, leaving out repeats between chunks changes nothing.
-- expect: UnequalTerms
-- because: [] !=
module CA31H.RepeatDropped where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA27P.Controls using (turns)
open import CA31H.Controls

accepted : without-repeat 2 (x , y , tt) [] 2 turns ((3 , 3 ∷ []) ∷ (1 , []) ∷ []) ≡ cut-asked 2 (x , y , tt) [] 2 turns ((3 , 3 ∷ []) ∷ (1 , []) ∷ [])
accepted = refl

refused : without-repeat 2 (x , y , tt) [] 2 turns ((3 , []) ∷ (3 , []) ∷ []) ≡ cut-asked 2 (x , y , tt) [] 2 turns ((3 , []) ∷ (3 , []) ∷ [])
refused = refl
