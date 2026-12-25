{-# OPTIONS --safe --cubical-compatible #-}

-- What a stopped path finds later belongs in its place, not behind the other answers.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA19C.PutBehind where

open import Kics.Base
open import Kics.Runtime using (answers)
open import CA15B.Program using (none)
open import CA18C.Controls
open import CA19C.Noted
open import CA19C.Controls

accepted : appended 3 1 1 (none 3) twins ≡ answers (noted-runs 2 twins)
accepted = refl

refused : appended 3 1 1 (none 3) cut-left ≡ answers (noted-runs 2 cut-left)
refused = refl
