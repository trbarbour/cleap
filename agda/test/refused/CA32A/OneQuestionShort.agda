{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32A: the loops are claimed for fuel b + c less one.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA32A.OneQuestionShort where

open import Agda.Builtin.Nat using (_*_)
open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (ask-joined)
open import CA32A.Exact
open import CA32A.Loops

accepted : ask-joined 9 4 4 2 6 ≡ outcome (filled (4 *_) 4 4 2) exhausted
accepted = finished 9 4 4 2 6 tt

refused : ask-joined 9 4 4 2 5 ≡ outcome (filled (4 *_) 4 4 2) exhausted
refused = finished 9 4 4 2 5 tt
