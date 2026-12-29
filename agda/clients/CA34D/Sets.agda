{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34D: CA33E's fifteen regions as four sets. There is a tag for each region, and a member of the
-- family has the elements of the regions that it is part of. The four sets, their pairs and their triples
-- then have the numbers that CA33E gives to the regions, and all four share the last region.
module CA34D.Sets where

open import Kics.Base
open import Kics.Bag using (trans ; cong)
open import CA13D.Arithmetic using (smaller ; choose ; # ; _⊕_ ; arrange ; +-zero)
open import CA29D.Forest using (Family)
open import CA33E.Interval
open import CA33E.Right using (module Interval)
open import CA33E.Tight
open import CA34D.Finite

module Finite {n : Nat} = Interval (element-discrete n) Has elements shared shared-exact number number-right

private
  both : Bool → Bool → Bool
  both true  b = b
  both false _ = false

  -- For each tag: all its elements, or none
  only : {n : Nat} → Family Bool n → Sizes n → Sizes n
  only {zero}  _        _        = tt
  only {suc n} (bs , b) (xs , k) = only bs xs , choose b k 0

  each-both : {n : Nat} → Family Bool n → Family Bool n → Family Bool n
  each-both {zero}  _        _        = tt
  each-both {suc n} (bs , b) (cs , c) = each-both bs cs , both b c

  smaller-same : (k : Nat) → smaller k k ≡ k
  smaller-same k = by (k ≤ᵇ k)
    where
    open import CA13D.Arithmetic using (_≤ᵇ_)
    by : (b : Bool) → choose b k k ≡ k
    by true  = refl
    by false = refl

  smaller-none : (k : Nat) → smaller k 0 ≡ 0
  smaller-none zero    = refl
  smaller-none (suc _) = refl

  only-shared : {n : Nat} (bs cs : Family Bool n) (xs : Sizes n) → shared (only bs xs) (only cs xs) ≡ only (each-both bs cs) xs
  only-shared {zero}  _        _        _        = refl
  only-shared {suc n} (bs , b) (cs , c) (xs , k) = pair (only-shared bs cs xs) (by b c)
    where
    pair : {xs ys : Sizes n} {k l : Nat} → xs ≡ ys → k ≡ l → _≡_ {A = Sizes (suc n)} (xs , k) (ys , l)
    pair refl refl = refl
    by : (b c : Bool) → smaller (choose b k 0) (choose c k 0) ≡ choose (both b c) k 0
    by true  true  = smaller-same k
    by true  false = smaller-none k
    by false true  = refl
    by false false = refl

-- The tags in the order of `Regions`, the newest first. The oldest one is for all four.
sizes : Regions → Sizes 15
sizes r = ((((((((((((((tt , all) , xyz) , wyz) , wxz) , wxy) , yz) , xz) , xy) , wz) , wy) , wx) , z) , y) , x) , w
  where open Regions r

private
  I O : Bool
  I = true
  O = false

  --          all  xyz  wyz  wxz  wxy    yz   xz   xy   wz   wy   wx    z   y   x   w
  in-w in-x in-y in-z : Family Bool 15
  in-w = ((((((((((((((tt , I) , O) , I) , I) , I) , O) , O) , O) , I) , I) , I) , O) , O) , O) , I
  in-x = ((((((((((((((tt , I) , I) , O) , I) , I) , O) , I) , I) , O) , O) , I) , O) , O) , I) , O
  in-y = ((((((((((((((tt , I) , I) , I) , O) , I) , I) , O) , I) , O) , I) , O) , O) , I) , O) , O
  in-z = ((((((((((((((tt , I) , I) , I) , I) , O) , I) , I) , O) , I) , O) , O) , I) , O) , O) , O

four-sets : Regions → Family (Sizes 15) 4
four-sets r = (((tt , only in-w (sizes r)) , only in-x (sizes r)) , only in-y (sizes r)) , only in-z (sizes r)

private
  eight : (a b c e f g h q : Nat) → a + (b + (c + (e + (f + (g + (h + (q + 0))))))) ≡ a + ((b + (c + e)) + ((f + (g + h)) + q))
  eight a b c e f g h q = trans (arrange (a ∷ b ∷ c ∷ e ∷ f ∷ g ∷ h ∷ q ∷ 0 ∷ [])
      (# 0 ⊕ (# 1 ⊕ (# 2 ⊕ (# 3 ⊕ (# 4 ⊕ (# 5 ⊕ (# 6 ⊕ (# 7 ⊕ # 8)))))))) ((# 0 ⊕ ((# 1 ⊕ (# 2 ⊕ # 3)) ⊕ ((# 4 ⊕ (# 5 ⊕ # 6)) ⊕ # 7))) ⊕ # 8) refl)
    (+-zero _)

  four : (a b c q : Nat) → a + (b + (c + (q + 0))) ≡ a + ((b + c) + q)
  four a b c q = trans (arrange (a ∷ b ∷ c ∷ q ∷ 0 ∷ []) (# 0 ⊕ (# 1 ⊕ (# 2 ⊕ (# 3 ⊕ # 4)))) ((# 0 ⊕ ((# 1 ⊕ # 2) ⊕ # 3)) ⊕ # 4) refl) (+-zero _)

  same-proper : {w x y z wx wy wz xy xz yz wxy wxz wyz xyz w′ x′ y′ z′ wx′ wy′ wz′ xy′ xz′ yz′ wxy′ wxz′ wyz′ xyz′ : Nat} →
                w ≡ w′ → x ≡ x′ → y ≡ y′ → z ≡ z′ → wx ≡ wx′ → wy ≡ wy′ → wz ≡ wz′ → xy ≡ xy′ → xz ≡ xz′ → yz ≡ yz′ → wxy ≡ wxy′ → wxz ≡ wxz′ → wyz ≡ wyz′ → xyz ≡ xyz′ →
                proper w x y z wx wy wz xy xz yz wxy wxz wyz xyz ≡ proper w′ x′ y′ z′ wx′ wy′ wz′ xy′ xz′ yz′ wxy′ wxz′ wyz′ xyz′
  same-proper refl refl refl refl refl refl refl refl refl refl refl refl refl refl = refl

module _ (r : Regions) where
  open Regions r
  private
    s = sizes r

    two : (b c : Family Bool 15) → number (shared (only b s) (only c s)) ≡ number (only (each-both b c) s)
    two b c = cong number (only-shared b c s)

    three : (b c e : Family Bool 15) → number (shared (shared (only b s) (only c s)) (only e s)) ≡ number (only (each-both (each-both b c) e) s)
    three b c e = trans (cong (λ x → number (shared x (only e s))) (only-shared b c s)) (two (each-both b c) e)

  -- The fourteen numbers
  sets-numbers : Finite.numbers (only in-w s) (only in-x s) (only in-y s) (only in-z s) ≡ counted r
  sets-numbers = same-proper
    (eight w wx wy wz wxy wxz wyz all) (eight x wx xy xz wxy wxz xyz all) (eight y wy xy yz wxy wyz xyz all) (eight z wz xz yz wxz wyz xyz all)
    (trans (two in-w in-x) (four wx wxy wxz all)) (trans (two in-w in-y) (four wy wxy wyz all)) (trans (two in-w in-z) (four wz wxz wyz all))
    (trans (two in-x in-y) (four xy wxy xyz all)) (trans (two in-x in-z) (four xz wxz xyz all)) (trans (two in-y in-z) (four yz wyz xyz all))
    (trans (three in-w in-x in-y) (cong (wxy +_) (+-zero all))) (trans (three in-w in-x in-z) (cong (wxz +_) (+-zero all)))
    (trans (three in-w in-y in-z) (cong (wyz +_) (+-zero all))) (trans (three in-x in-y in-z) (cong (xyz +_) (+-zero all)))

  -- And all four together
  sets-all : number (shared (shared (shared (only in-w s) (only in-x s)) (only in-y s)) (only in-z s)) ≡ all
  sets-all = trans (cong (λ x → number (shared (shared x (only in-y s)) (only in-z s))) (only-shared in-w in-x s))
    (trans (cong (λ x → number (shared x (only in-z s))) (only-shared (each-both in-w in-x) in-y s)) (trans (two (each-both (each-both in-w in-x) in-y) in-z) (+-zero all)))
