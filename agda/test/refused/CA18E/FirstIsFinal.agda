{-# OPTIONS --safe --cubical-compatible #-}

-- The caller fits the first round. The next round asked for `b`, and there it differs.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA18E.FirstIsFinal where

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

accepted : next 0 ((d , true) ∷ b-left) waiting-a ≡ next 0 b-left waiting-a
accepted = same-next 0 waiting-a b-left ((d , true) ∷ b-left) (refl , tt)

refused : next 0 b-right waiting-a ≡ next 0 b-left waiting-a
refused = same-next 0 waiting-a b-left b-right (refl , tt)
