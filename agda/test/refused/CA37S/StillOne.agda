{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37S: the solve that says that two parts share nothing makes two queues of one, also if nobody looks.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA37S.StillOne where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA37H.Paced using (waiting)
open import CA37S.Controls

accepted : size (Shown.each-one (Four.after waiting (4 ∷ []))) ≡ 1
accepted = refl

refused : size (Shown.each-one (Four.after waiting (5 ∷ []))) ≡ 1
refused = refl
