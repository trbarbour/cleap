{-# OPTIONS --safe --cubical-compatible #-}

-- An append that goes on to the right side as it is. It has the right answers, and says that nothing is missing.
-- expect: UnequalTerms
-- because: exhausted != cut
module CA13A.CutForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream

forgetful : {A : Set} → Stream A → Stream A → Stream A
forgetful (yield v s) t = yield v (forgetful s t)
forgetful (done _)    t = t

accepted : append (done cut) (yield 7 (done exhausted)) ≡ yield 7 (done cut)
accepted = refl

refused : forgetful (done cut) (yield 7 (done exhausted)) ≡ yield 7 (done cut)
refused = refl
