{-# OPTIONS --safe --cubical-compatible #-}

-- The question for `b` was asked on the way to failures only. It counts all the same.
-- expect: UnequalTerms
-- because: just true != nothing of type Maybe Bool
module CA18E.FailedQuestion where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Replay using (each-of)
open import CA14G.Machine
open import CA14G.Bands using (defer)
open import CA16C.Footprint
open import CA18E.Rebase
open import CA18E.Replay
open import CA18E.Machine
open import CA18E.Controls
open Keep

accepted : first 1 ((d , true) ∷ []) barren ≡ first 1 [] barren
accepted = same-first 1 barren [] ((d , true) ∷ []) (refl , refl , tt)

refused : first 1 b-right barren ≡ first 1 [] barren
refused = same-first 1 barren [] b-right (refl , refl , tt)
