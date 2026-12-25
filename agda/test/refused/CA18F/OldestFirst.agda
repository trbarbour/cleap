{-# OPTIONS --safe --cubical-compatible #-}

-- Without the labels both orders look the same. The labels tell them apart.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA18F.OldestFirst where

open import Kics.Base
import CA17D.Machine as C
open import CA18F.Atomic using (closed)
open import CA18F.Controls

accepted : found (C.opened 0 (reversed (C.later (closed plain))) []) ≡ found (C.opened 0 (C.later (closed plain)) [])
accepted = refl

refused : found (C.opened 0 (reversed (C.later (closed ended))) []) ≡ found (C.opened 0 (C.later (closed ended)) [])
refused = refl
