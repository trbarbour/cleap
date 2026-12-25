{-# OPTIONS --safe --cubical-compatible #-}

-- The guard of `redrawn` asks at a place of its own. The program with x in the guard asks where x was drawn.
-- expect: UnequalTerms
-- because: redrawnᴸ ≡ change-program
module CA13F.DrawnAfresh where

open import Kics.Base
open import CA11H.Workload
open import CA13F.Look
open import CA13F.Lifted

accepted : programFor coin-links redrawn ≡ redrawn-program
accepted = refl

refused : programFor coin-links redrawn ≡ change-program
refused = refl
