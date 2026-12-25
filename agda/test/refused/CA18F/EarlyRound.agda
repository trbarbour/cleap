{-# OPTIONS --safe --cubical-compatible #-}

-- With one choice still untouched no answer can be given: it may be the first.
-- expect: UnequalTerms
-- because: preparing != running of type Phase
module CA18F.EarlyRound where

open import Kics.Base
open import CA18F.Machine
open import CA18F.Controls

accepted : (latest (resume 3 (raise 0 ended)) ≡ []) × (phase (resume 4 (raise 0 ended)) ≡ running)
accepted = refl , refl

refused : phase (resume 3 (raise 0 ended)) ≡ running
refused = refl
