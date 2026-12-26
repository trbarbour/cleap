{-# OPTIONS --safe --cubical-compatible #-}

-- Four answers stand for eight assignments, because each path leaves one requested key open.
-- expect: UnequalTerms
-- because: 8 != 4 of type Nat
module CA21E.EndsForRows where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Runtime using (answers ; search)
open import CA14C.Project using (size)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (xyz ; sevens)
open import CA21E.Fates

accepted : winning (count 3 xyz 2 [] (tree sevens)) ≡ two^ 1 * size (answers (search 2 [] (tree sevens)))
accepted = refl

refused : winning (count 3 xyz 2 [] (tree sevens)) ≡ size (answers (search 2 [] (tree sevens)))
refused = refl
