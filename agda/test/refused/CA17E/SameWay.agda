{-# OPTIONS --safe --cubical-compatible #-}

-- The value (2,1) is read twice. The two readings are different derivations, so they aren't one answer told twice.
-- expect: UnequalTerms
module CA17E.SameWay where

open import Kics.Base
open import Kics.Runtime
open import CA17E.Certified
open import CA17E.Controls

itself : F.derived second ≡ F.derived second
itself = refl

one-way : F.derived second ≡ F.derived fourth
one-way = refl
