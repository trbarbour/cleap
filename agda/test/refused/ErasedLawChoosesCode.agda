{-# OPTIONS --safe --erased-cubical --erasure --guardedness #-}

-- The same with a theorem in place of a route: a path can't be turned into a code.
-- expect: DefinitionIsErased
-- because: is-transport is declared erased
module ErasedLawChoosesCode where

open import Agda.Primitive.Cubical using (i0)
open import Interface.Choice
open import Univalence.Verified

runs : Side → Code
runs s = Verified.convert straight-verified s

from-the-law : Side → Code
from-the-law s = Verified.is-transport straight-verified s i0
