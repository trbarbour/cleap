{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33D: all pairs of the planes and all triples but one are solved. The verdict isn't a number yet.
-- expect: UnequalTerms
-- because: nothing != just 58
module CA33D.MissingTriple where

open import Kics.Base
open import CA33D.Classes
open import CA33D.Controls

accepted : number-of (said directions planes (needed-pairs (with-classes directions) ++ needed-triples (with-classes directions))) ≡ just 58
accepted = refl

refused : number-of (said directions planes (needed-pairs (with-classes directions) ++ but-one (needed-triples (with-classes directions)))) ≡ just 58
refused = refl
