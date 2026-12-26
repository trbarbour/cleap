{-# OPTIONS --safe --cubical-compatible #-}

-- The linear bound, claimed for numbers that grow by one.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA23A.NotDoubling where

open import Kics.Base
open import CA23A.Exact

accepted : Doubling 0 (1 ∷ 2 ∷ 4 ∷ 8 ∷ [])
accepted = tt , (tt , (tt , (tt , tt)))

refused : Doubling 0 (1 ∷ 2 ∷ 3 ∷ 4 ∷ [])
refused = tt , (tt , (tt , (tt , tt)))
