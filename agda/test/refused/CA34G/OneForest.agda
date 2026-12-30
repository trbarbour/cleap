{-# OPTIONS --safe --cubical-compatible #-}

-- One forest for two terms that want different edges, taken for a forest for each. For the lower limits it makes no difference here.
-- expect: UnequalTerms
-- because: 4 != 3
module CA34G.OneForest where

open import Kics.Base
open import CA33G.Controls using (by-first)
open import CA34G.Controls
open import CA34G.Forests

accepted : lowest (limits-by shared by-first triangle) ≡ lowest (limits-by separate by-first triangle)
accepted = refl

refused : highest (limits-by shared by-first triangle) ≡ highest (limits-by separate by-first triangle)
refused = refl
