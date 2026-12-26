{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22K, what the tests cost: how many pairs of keys they compare. A look into the
-- decisions compares one key with each decision up to the one that is found.
module CA22K.Overhead where

open import Kics.Base
open import Kics.Runtime
open import Agda.Builtin.Nat using (_*_)
open import CA13I.Keys using (known)
open import CA22K.Tests

count : {A : Set} → List A → Nat
count []       = 0
count (_ ∷ xs) = suc (count xs)

looking : ID → List ID → Nat
looking i []       = 0
looking i (k ∷ ks) = by (sameID i k)
  module Looking where
  by : Bool → Nat
  by true  = 1
  by false = suc (looking i ks)

deciding : ID → Decisions → Nat
deciding i []            = 0
deciding i ((j , _) ∷ δ) = by (sameID i j)
  module Deciding where
  by : Bool → Nat
  by true  = 1
  by false = suc (deciding i δ)

-- The test before the search
before : Decisions → List ID → List ID → Nat
before δ []       ks = 0
before δ (i ∷ is) ks = deciding i δ + by (decided i δ)
  module Before where
  past : Bool → Nat
  past true  = 0
  past false = before δ is ks
  by : Maybe Bool → Nat
  by (just _) = before δ is ks
  by nothing  = looking i ks + past (known i ks)

-- The test at a success
at-success : Decisions → List ID → Nat
at-success []              ks = 0
at-success ((i , _) ∷ own) ks = looking i ks + past (known i ks)
  module At-success where
  past : Bool → Nat
  past true  = 0
  past false = at-success own ks

------------------------------------------------------------------------
-- The greatest it can be

private
  up : (a b : Nat) → a ≤ b → a ≤ suc b
  up zero    b       p = tt
  up (suc a) (suc b) p = up a b p

  more : (a b : Nat) → a ≤ b + a
  more a zero    = ≤-refl a
  more a (suc b) = up a (b + a) (more a b)

  plus : (a a′ b b′ : Nat) → a ≤ a′ → b ≤ b′ → a + b ≤ a′ + b′
  plus zero    a′       b b′ p q = trans-≤ b b′ (a′ + b′) q (more b′ a′)
    where
    trans-≤ : (x y z : Nat) → x ≤ y → y ≤ z → x ≤ z
    trans-≤ zero    y       z       p q = tt
    trans-≤ (suc x) (suc y) (suc z) p q = trans-≤ x y z p q
  plus (suc a) (suc a′) b b′ p q = plus a a′ b b′ p q

looking-most : (i : ID) (ks : List ID) → looking i ks ≤ count ks
looking-most i []       = tt
looking-most i (k ∷ ks) = go (sameID i k)
  where
  go : (c : Bool) → Looking.by i k ks c ≤ suc (count ks)
  go true  = tt
  go false = looking-most i ks

deciding-most : (i : ID) (δ : Decisions) → deciding i δ ≤ count δ
deciding-most i []            = tt
deciding-most i ((j , b) ∷ δ) = go (sameID i j)
  where
  go : (c : Bool) → Deciding.by i j b δ c ≤ suc (count δ)
  go true  = tt
  go false = deciding-most i δ

at-success-most : (own : Decisions) (ks : List ID) → at-success own ks ≤ count own * count ks
at-success-most []              ks = tt
at-success-most ((i , b) ∷ own) ks = plus (looking i ks) (count ks) (At-success.past i b own ks (known i ks)) (count own * count ks) (looking-most i ks) (go (known i ks))
  where
  go : (c : Bool) → At-success.past i b own ks c ≤ count own * count ks
  go true  = tt
  go false = at-success-most own ks

before-most : (δ : Decisions) (is ks : List ID) → before δ is ks ≤ count is * (count δ + count ks)
before-most δ []       ks = tt
before-most δ (i ∷ is) ks = split (deciding i δ + Before.by δ i is ks (decided i δ)) (count δ) (count ks) (plus (deciding i δ) (count δ) (Before.by δ i is ks (decided i δ)) (count ks + rest) (deciding-most i δ) (go (decided i δ)))
  where
  rest = count is * (count δ + count ks)
  past : (c : Bool) → Before.past δ i is ks c ≤ rest
  past true  = tt
  past false = before-most δ is ks
  go : (d : Maybe Bool) → Before.by δ i is ks d ≤ count ks + rest
  go (just _) = plus 0 (count ks) (before δ is ks) rest tt (before-most δ is ks)
  go nothing  = plus (looking i ks) (count ks) (Before.past δ i is ks (known i ks)) rest (looking-most i ks) (past (known i ks))
  split : (a x y : Nat) → a ≤ x + (y + rest) → a ≤ (x + y) + rest
  split a x y p = by (assoc x y) p
    where
    assoc : (x y : Nat) → x + (y + rest) ≡ (x + y) + rest
    assoc zero    y = refl
    assoc (suc x) y = suc-≡ (assoc x y)
      where
      suc-≡ : {m n : Nat} → m ≡ n → suc m ≡ suc n
      suc-≡ refl = refl
    by : {m n : Nat} → m ≡ n → a ≤ m → a ≤ n
    by refl p = p
