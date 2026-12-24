{-# OPTIONS --safe --cubical-compatible #-}

-- Addition by digits is accepted by its two recursion equations. This one drops the carry of 1 + 2.
-- expect: UnequalTerms
-- because: c != inc c
module CA9A.LostCarry where

open import Kics.Base
open import CA9A.Naturals

lossy : Bin → Bin → Bin
lossy e       c       = c
lossy (one b) e       = one b
lossy (two b) e       = two b
lossy (one b) (one c) = two (lossy b c)
lossy (one b) (two c) = one (lossy b c)
lossy (two b) (one c) = one (inc (lossy b c))
lossy (two b) (two c) = two (inc (lossy b c))

accepted : (c : Bin) → inc e ⊕ two c ≡ inc (e ⊕ two c)
accepted c = refl

refused : (c : Bin) → lossy (inc e) (two c) ≡ inc (lossy e (two c))
refused c = refl
