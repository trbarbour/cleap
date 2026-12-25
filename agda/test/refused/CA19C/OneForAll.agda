{-# OPTIONS --safe --cubical-compatible #-}

-- Equal values don't have one region in common.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA19C.OneForAll where

open import Kics.Base
open import Kics.Runtime using (answers)
open import CA15B.Program using (none)
open import CA18C.Controls
open import CA19C.Noted
open import CA19C.Controls

accepted : attach (regions 3 2 (none 3) twins) (answers (runs 2 twins)) ≡ answers (noted-runs 2 twins)
accepted = refl

refused : attach (⟪ F , — , — ⟫ ∷ ⟪ F , — , — ⟫ ∷ []) (answers (runs 2 twins)) ≡ answers (noted-runs 2 twins)
refused = refl
