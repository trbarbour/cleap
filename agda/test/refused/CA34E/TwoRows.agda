{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34E: three rows with x ≢ y make a fourth one. Two rows don't, since the reversals cancel.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA34E.TwoRows where

open import Kics.Base
open import CA13H.Store using (not)
open import CA34E.Closed

accepted : odd false false true ≡ not (odd true true false)
accepted = refl

refused : plus false true ≡ not (plus true false)
refused = refl
