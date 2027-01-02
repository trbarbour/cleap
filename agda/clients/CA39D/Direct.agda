{-# OPTIONS --safe --cubical-compatible #-}

module CA39D.Direct where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family ; at)
open import CA35F.Solved using (solve-block)
open import CA37G.Packed using (counted ; meet-blocks)
open import CA37G.Walk using (module Walk)
open import CA39D.Store

private variable
  j n : Nat

module Direct (xs : Family (Block j) n) (es : List (For.Entry xs)) where
  open For xs

  -- Only original members carry keys. A packed result, even of the
  -- same size or image as an input, cannot later match a pair key.
  data Item : Set where
    single : (a : Var n) (c : Pair) → counted (solve-block (at xs a)) ≡ just c → Item
    combined : Block j → Item

  image : Item → Block j
  image (single _ c _) = fst c
  image (combined x) = x

  wrap-result : Maybe Pair → Maybe (Item × Nat)
  wrap-result nothing = nothing
  wrap-result (just (x , k)) = just (combined x , k)

  use : {a b : Var n} → Hit a b → Block j → Block j → Maybe Pair
  use miss x y = meet-blocks x y
  use (forward c _) _ _ = just c
  use (backward c _) _ _ = just c

  meet : Item → Item → Maybe (Item × Nat)
  meet (single a c _) (single b d _) = wrap-result (use (find a b es) (fst c) (fst d))
  meet x y = wrap-result (meet-blocks (image x) (image y))

  open Walk meet public

  initial : List (Var n) → List Member
  initial [] = []
  initial (a ∷ as) = by (counted (solve-block (at xs a))) refl
    where
    by : (r : Maybe Pair) → counted (solve-block (at xs a)) ≡ r → List Member
    by nothing e = initial as
    by (just c) e = (single a c e , snd c) ∷ initial as
