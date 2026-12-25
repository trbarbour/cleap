{-# OPTIONS --safe --cubical-compatible #-}

-- A continuation sees the bit it is given, and no unknown behind it. There is no name to write.
-- expect: UnequalTerms
-- because: !=< ⊥
module CA15D.GiversUnknown where

open import Kics.Base
open import CA13H.Language
open import CA15D.Rows
open import CA15D.Controls

accepted : Next 1 1
accepted = next 1 [] (single (false , just (inr (inl tt))))

refused : Next 1 1
refused = next 1 [] (single (false , just (inr (inr (inl tt)))))
