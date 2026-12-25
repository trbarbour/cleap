{-# OPTIONS --safe --cubical-compatible #-}

-- An append that stops at a cut on the left. It has the right status, and loses the answers of the right side.
-- expect: UnequalTerms
-- because: done cut != yield 7 (done cut)
module CA13A.CutEndsStream where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream

hasty : {A : Set} → Stream A → Stream A → Stream A
hasty (yield v s)      t = yield v (hasty s t)
hasty (done exhausted) t = t
hasty (done cut)       t = done cut

same-status : final (hasty (done cut) (yield 7 (done exhausted))) ≡ final (append (done cut) (yield 7 (done exhausted)))
same-status = refl

accepted : append (done cut) (yield 7 (done exhausted)) ≡ yield 7 (done cut)
accepted = refl

refused : hasty (done cut) (yield 7 (done exhausted)) ≡ yield 7 (done cut)
refused = refl
