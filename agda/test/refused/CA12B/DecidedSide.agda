{-# OPTIONS --safe --cubical-compatible #-}

-- The key is decided above: there is no path into the other side.
-- expect: UnequalTerms
-- because: !=< ⊤
module CA12B.DecidedSide where

open import Kics.Base
open import Kics.Runtime
open import CA12B.Paths
open import CA12B.Controls using (a; below; expensive)

accepted : Terminal ((a , true) ∷ []) expensive
accepted = inl (inr tt)

refused : Terminal [] below
refused = inl (inl (inr tt))
