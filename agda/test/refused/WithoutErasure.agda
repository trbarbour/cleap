{-# OPTIONS --safe --erased-cubical --guardedness #-}

-- Without `--erasure` this mode may import a full Cubical module, and can use
-- nothing from it.
-- expect: CubicalNotErasure
-- because: can only be used
module WithoutErasure where

open import Interface.Choice
open import Univalence.Choice using (forward)

law = forward straight
