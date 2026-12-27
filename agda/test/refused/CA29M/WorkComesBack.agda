{-# OPTIONS --safe --cubical-compatible #-}

-- After a record is given up its places serve again. Here its four visits are called free for others too.
-- expect: UnequalTerms
-- because: 9 != 5 of type Nat
module CA29M.WorkComesBack where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA27M.Controls using (in-each-other ; second)
open import CA29M.Controls
open import CA29M.Scoped
open import CA29M.Tally

accepted : Kept {⊥} 0 5 9 (yield (no-place 5 4) (yield (made 5 5) (yield (released 5) (done exhausted))))
accepted = 5 , refl , refl , 0 , 0 , refl , refl , 0 , refl , refl

refused : Kept {⊥} 0 5 9 (yield (no-place 5 4) (yield (made 5 9) (yield (released 5) (done exhausted))))
refused = 5 , refl , refl , 0 , 0 , refl , refl , 0 , refl , refl
