{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: (0 , 1) ∷ [] != [] of type List CA36I.Layouts.Row
module CA39J.Glued where

open import Kics.Base
open import CA38J.Lines
open import CA39J.Controls

clean-page : read-all old next ≡ found (page ∷ []) (unfinished [])
clean-page = refl

unsafe-append : read-all old (tail ++ next) ≡ found (page ∷ []) (unfinished [])
unsafe-append = refl
