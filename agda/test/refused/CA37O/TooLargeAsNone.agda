{-# OPTIONS --safe --cubical-compatible #-}

-- A program that was refused for a large number, offered as one that grants 0. One that grants 0 does.
-- expect: UnequalTerms
-- because: nothing != just 0 of type Maybe Nat
module CA37O.TooLargeAsNone where

open import Kics.Base
open import CA36O.Language using (always)
open import CA37O.Bounded
open import CA37O.Controls

granted : Called → Maybe Nat
granted (decided n _ _) = just n
granted _               = nothing

grants-none : granted (one-call 2 (always 0) 1) ≡ just 0
grants-none = refl

refused : granted (one-call 2 (always 3) 1) ≡ just 0
refused = refl
