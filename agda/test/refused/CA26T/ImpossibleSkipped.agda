{-# OPTIONS --safe --cubical-compatible #-}

-- Impossible prefixes are skipped as if they had solutions.
-- expect: UnequalTerms
-- because: != nothing of type Maybe (CA14C.Program.Bits 3)
module CA26T.ImpossibleSkipped where

open import Kics.Base
open import CA20C.Controls using (xyz)
open import CA26T.Controls
open import CA26T.Exact using (nth)
open import CA26T.Prefixes

accepted : nth (under both-equal []) 1 ≡ in-it (prefix-of 2 (paid 3 2 [] xyz) 1) λ ε → nth (under both-equal ε)
accepted = refl

refused : nth (under both-equal []) 2 ≡ in-it (prefix-of 2 (paid 3 2 [] xyz) 2) λ ε → nth (under both-equal ε)
refused = refl
