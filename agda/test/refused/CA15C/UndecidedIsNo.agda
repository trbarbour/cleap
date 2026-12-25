{-# OPTIONS --safe --cubical-compatible #-}

-- A solver that stopped doesn't answer `no`, though the complete ones do.
-- expect: UnequalTerms
-- because: unknown != no of type Answer
module CA15C.UndecidedIsNo where

open import Kics.Base
open import CA15C.Client
open import CA15C.Aged
open import CA15C.Owing
open import CA15C.Controls

accepted : ask aged broken ≡ no
accepted = refl

refused : ask (owing 2) broken ≡ no
refused = refl
