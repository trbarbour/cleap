{-# OPTIONS --safe --cubical-compatible #-}

module CA39D.Store where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family ; at)
open import CA37G.Packed using (meet-blocks)

private variable
  j n : Nat

data Policy : Set where
  off all : Policy
  last : Nat → Policy

-- Compare original occurrences, even after a region changes order.
match : (a b : Var n) → Maybe (a ≡ b)
match {suc n} (inl _) (inl _) = just refl
match {suc n} (inl _) (inr _) = nothing
match {suc n} (inr _) (inl _) = nothing
match {suc n} (inr a) (inr b) with match a b
... | nothing = nothing
... | just refl = just refl

module For (xs : Family (Block j) n) where
  Pair = Block j × Nat

  Solved : Var n → Var n → Pair → Set
  Solved a b c = meet-blocks (at xs a) (at xs b) ≡ just c

  record Entry : Set where
    constructor entry
    field
      left right : Var n
      result : Pair
      correct : Solved left right result

  data Hit (a b : Var n) : Set where
    miss : Hit a b
    forward : (c : Pair) → Solved a b c → Hit a b
    backward : (c : Pair) → Solved b a c → Hit a b

  find : (a b : Var n) → List Entry → Hit a b
  find a b [] = miss
  find a b (entry x y c e ∷ es) with match a x | match b y
  ... | just refl | just refl = forward c e
  ... | _ | _ with match a y | match b x
  ...   | just refl | just refl = backward c e
  ...   | _ | _ = find a b es

  record Cache : Set where
    constructor cache
    field
      kept : List Entry
      made evicted : Nat
  open Cache public

  put : Policy → Entry → Cache → Cache
  put off e t = t
  put all e (cache es m d) = cache (e ∷ es) (suc m) d
  put (last k) e (cache es m d) = through k (e ∷ es)
    where
    through : Nat → List Entry → Cache
    through _ [] = cache [] (suc m) d
    through zero (_ ∷ _) = cache [] (suc m) (suc d)
    through (suc r) (x ∷ rest) with through r rest
    ... | cache ys p q = cache (x ∷ ys) p q
