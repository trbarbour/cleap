{-# OPTIONS --safe --cubical-compatible #-}

-- The screen after a stripped text, read as the rows that were found. A bare layout can't do that.
-- `CA37I.Controls.read-wrong` says what is read.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA37I.ReadMixed where

open import Kics.Base
open import CA36I.Layouts using (understood)
open import CA37I.Adapter using (old)
open import CA37I.Controls using (mixed)

reads : understood old mixed ≡ just ((0 , 1) ∷ (2 , 0) ∷ [])
reads = refl
