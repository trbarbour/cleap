{-# OPTIONS --safe --cubical --guardedness #-}

-- From the correspondences of the core, whose laws are builtin equalities, to the
-- equivalences of the Cubical library. Every route that uses the library pays for
-- this, and pays once.
module Univalence.Bridge where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Equality using (eqToPath)

import Kics.Bag as K

asIso : {A B : Type} → A K.≅ B → Iso A B
asIso c .Iso.fun        = K.to c
asIso c .Iso.inv        = K.from c
asIso c .Iso.rightInv b = eqToPath (K.to-from c b)
asIso c .Iso.leftInv  a = eqToPath (K.from-to c a)

asEquiv : {A B : Type} → A K.≅ B → A ≃ B
asEquiv c = isoToEquiv (asIso c)
