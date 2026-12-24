{-# OPTIONS --safe --erased-cubical --erasure #-}
-- Agda issue 6990: `flipped` is proved to be false, and the compiled program prints true.
module I6990 where

open import Agda.Primitive.Cubical renaming (primTransp to transp; primINeg to ~_; primIMax to _∨_)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to Path)
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import ErasedMatch
import Univalence

-- The path that swaps the Booleans is erased, as it must be here.
@0 swap : Path Bool Bool
swap = Univalence.swap

-- The boxes of its ends are equal, also at run time: a box holds nothing there. This is legitimate.
boxes : Path {A = Box Set} [ Bool ] [ Bool ]
boxes i = [ swap i ]

toEq : ∀ {ℓ} {A : Set ℓ} {x y : A} → Path x y → x ≡ y
toEq {x = x} p = transp (λ i → x ≡ p i) i0 refl

-- The step at fault takes the erased path out of its box.
bools : Bool ≡ Bool
bools = unbox (toEq boxes)

cast : {A B : Set} → A ≡ B → A → B
cast refl a = a

flipped : Bool
flipped = cast bools true
