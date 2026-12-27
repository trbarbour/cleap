{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30F: two blocks with two tuples each, which share one. Their sizes don't show that one
-- lies in the other. The number of the pair has to be that of a block.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA30F.SameSize where

open import Kics.Base
open import CA27F.Union using (tuples)
open import CA28P.Three using (triple)
open import CA29E.Controls using (x-true ; h-true ; unlike)
open import CA30F.Controls using (every)
open import CA30F.Exact using (first-in-second)

accepted : tuples (triple x-true every unlike) ≡ _
accepted = first-in-second x-true every unlike refl

refused : tuples (triple x-true h-true unlike) ≡ _
refused = first-in-second x-true h-true unlike refl
