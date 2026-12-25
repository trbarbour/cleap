{-# OPTIONS --safe --cubical-compatible #-}

-- The waiting choices keep the first caller's path, with its decision on `b`.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA18E.CopiedPaths where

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

accepted : each-of (at b-right) (owing (first 0 b-left later-b)) ≡ defer 0 b-right later-b
accepted = refl

refused : defer 0 b-left later-b ≡ defer 0 b-right later-b
refused = refl
