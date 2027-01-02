{-# OPTIONS --safe --cubical-compatible #-}

module CA39D.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; _is_)
open import CA27F.Union using (Block ; block)
open import CA29D.Forest using (Family)
open import CA37G.Packed using (meet-blocks)
open import CA39D.Store

-- The hidden bit of the first occurrence is unconstrained.
wide zero-bit one-bit : Block 1
wide = block 2 (tt , inl tt) []
zero-bit = block 1 (tt , inl tt) (inl tt is false ∷ [])
one-bit = block 1 (tt , inl tt) (inl tt is true ∷ [])

xs : Family (Block 1) 4
xs = (((tt , one-bit) , zero-bit) , zero-bit) , wide

a b c d : Var 4
a = inl tt
b = inr (inl tt)
c = inr (inr (inl tt))
d = inr (inr (inr (inl tt)))

open For xs

from-pair : Maybe Pair → Pair
from-pair nothing = wide , 0
from-pair (just z) = z

z = from-pair (meet-blocks wide zero-bit)
o = from-pair (meet-blocks wide one-bit)

both = entry a b z refl ∷ entry a d o refl ∷ []

number : {i k : Var 4} → Hit i k → Maybe Nat
number miss = nothing
number (forward t _) = just (snd t)
number (backward t _) = just (snd t)

reverse : number (find b a both) ≡ just 1
reverse = refl

different-occurrence : number (find a c both) ≡ nothing
different-occurrence = refl

-- Equal counts. The next intersection distinguishes the two packed answers.
right : snd (from-pair (meet-blocks (fst z) zero-bit)) ≡ 1
right = refl
wrong : meet-blocks (fst o) zero-bit ≡ nothing
wrong = refl

limited = put (last 1) (entry a d o refl) (put (last 1) (entry a b z refl) (cache [] 0 0))
lost : _≡_ {A = Nat × Maybe Nat} (evicted limited , number (find a b (kept limited))) (1 , nothing)
lost = refl
