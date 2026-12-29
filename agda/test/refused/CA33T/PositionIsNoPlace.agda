{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33T: the second number asked for is row 1, behind one that has no row. Its place in the text is the first one.
-- At the second place stands another row, with nothing behind it.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA33T.PositionIsNoPlace where

open import Kics.Base
open import CA33T.Controls using (opened-rows)
open import CA33T.Right using (entry)

row-1 : Maybe (List (List Bool))
row-1 = just ((true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ [])

accepted : entry opened-rows 0 ≡ row-1
accepted = refl

refused : entry opened-rows 1 ≡ row-1
refused = refl
