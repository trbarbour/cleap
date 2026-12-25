{-# OPTIONS --safe --cubical-compatible #-}

-- The bound of twice as many is wrong if choices wait at the beginning.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA18F.NoInitialLength where

open import Kics.Base
open import Kics.Runtime
open import CA17B.Controls using (constant)
open import CA11F.Machine using (length)
import CA17D.Machine as C
open import CA18F.Atomic
open import CA18F.Controls

accepted : stretched constant 1 four-waiting ≤ (1 + 1) + length (C.later (C.now′ four-waiting))
accepted = tt

refused : stretched constant 1 four-waiting ≤ 1 + 1
refused = tt
