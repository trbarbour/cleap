{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: false != true
--
-- `crossed` needs both bits of the key of `x`. A walk that marked the keys of both sides
-- would accept the path that always goes on.
module CA30C.Opposite where

open import Kics.Base
open import CA28O.Way using (all-on)
open import CA30C.Controls using (two; opposite)
open import CA30C.Once using (once-route?)
open import CA30C.Use using (shown)

-- One path has all keys of `weighed`.
neighbour : shown (once-route? all-on two) ≡ true
neighbour = refl

claim : shown (once-route? all-on opposite) ≡ true
claim = refl
