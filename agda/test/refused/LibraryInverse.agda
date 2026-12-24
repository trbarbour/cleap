{-# OPTIONS --safe --cubical --guardedness #-}

-- The library's inverse map on closed data. Its proof of the property is a transport
-- of a builtin equality, which doesn't reduce.
-- expect: UnequalTerms
-- because: transpX-_≡_
module LibraryInverse where

open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)

import Kics.Base as K
import Kics.Bag as K
open import Kics.Runtime using (Decisions; ID; Tree; Derivation)
open import Link.Follow using (Corresponds)
open import Orders
open import Univalence.Bridge
import Univalence.ByLibrary as Library
open import Univalence.Compare

back : Iso.inv (Library.located K.[] left-first right-first two-orders i) (other-order , K.refl) ≡ (one-order , i-left)
back = refl
