{-# OPTIONS --safe --cubical-compatible #-}

-- The value (2,1) is read twice, at two places. They aren't one, so by `derived-once` neither are their derivations
-- (CA17E.Controls.two-ways). It is stated here for the places: with the derivations Agda's message is too long for the check.
-- expect: UnequalTerms
-- because: inl refl != inr (inr (inl refl))
module CA17E.OnePlace where

open import Kics.Base
open import CA17E.Controls

itself : second ≡ second
itself = refl

one-place : second ≡ fourth
one-place = refl
