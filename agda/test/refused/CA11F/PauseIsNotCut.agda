{-# OPTIONS --safe --cubical-compatible #-}

-- One list of answers and pending failures. A pause isn't the status `cut`, which ends a run.
-- expect: UnequalTerms
-- because: paused != finished cut
module CA11F.PauseIsNotCut where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine
open import CA11F.Controls using (residual)

accepted : phase (resume 3 (start 1 [] residual)) ≡ finished cut
accepted = refl

refused : phase (resume 2 (start 2 [] residual)) ≡ finished cut
refused = refl
