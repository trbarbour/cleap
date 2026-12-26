{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22N, one limit for every second search against the fuel that is left. CA21N's client
-- gives each second search the whole limit again. That is another question than the search of the
-- pair. The two agree when the search of the pair isn't cut.
module CA22N.Limits where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA20L.Priced using (joined)
import CA20L.Product as Product
open Product using (pair ; pairs ; pairs-right)
open import CA21N.Client using (again ; shared-once ; at-answers ; at-answersC ; each-with ; once-is-enough)
open import CA22N.Bridge using (to-source)

private variable
  A B : Set

Finished : Outcome A → Set
Finished o = status o ≡ exhausted

private
  both-first : (p q : Status) → both p q ≡ exhausted → p ≡ exhausted
  both-first exhausted q e = refl
  both-first cut       q ()

  both-second : (p q : Status) → both p q ≡ exhausted → q ≡ exhausted
  both-second exhausted q e = e
  both-second cut       q ()

  lower : (n m : Nat) → suc n ≤ m → n ≤ m
  lower zero    m       p = tt
  lower (suc n) (suc m) p = lower n m p

-- A search that wasn't cut gives the same with more fuel.
more-fuel  : (t : Tree A) (m n : Nat) (δ : Decisions) → m ≤ n → Finished (search m δ t) → search n δ t ≡ search m δ t
more-fuelC : (d : Maybe Bool) (m n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → m ≤ n → Finished (searchC d m δ i l r) → searchC d n δ i l r ≡ searchC d m δ i l r
more-fuel (ret a)        m n δ p e = refl
more-fuel (choice i l r) m n δ p e = more-fuelC (decided i δ) m n δ i l r p e
more-fuel fail           m n δ p e = refl
more-fuelC (just false) m       n       δ i l r p e = more-fuel l m n δ p e
more-fuelC (just true)  m       n       δ i l r p e = more-fuel r m n δ p e
more-fuelC nothing      zero    n       δ i l r p ()
more-fuelC nothing      (suc m) zero    δ i l r () e
more-fuelC nothing      (suc m) (suc n) δ i l r p e = joined (more-fuel l m n _ p (both-first (status L) (status R) e)) (more-fuel r m n _ p (both-second (status L) (status R) e))
  where
  L = search m ((i , false) ∷ δ) l
  R = search m ((i , true) ∷ δ) r

private
  each-join : (a : A) (o p : Outcome B) → each-with a (join o p) ≡ join (each-with a o) (each-with a p)
  each-join a (outcome xs s) (outcome ys t) = go xs
    where
    go : (xs : List _) → each-with a (outcome (xs ++ ys) (both s t)) ≡ join (each-with a (outcome xs s)) (each-with a (outcome ys t))
    go []       = refl
    go (x ∷ xs) = cong (λ o → outcome ((a , x) ∷ answers o) (status o)) (go xs)

  -- The search of the second tree below one first answer
  below  : (a : A) (u : Tree B) (n : Nat) (δ : Decisions) → search n δ (u >>=ᵀ λ b → ret (a , b)) ≡ each-with a (search n δ u)
  belowC : (d : Maybe Bool) (a : A) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree B)
         → searchC d n δ i (l >>=ᵀ λ b → ret (a , b)) (r >>=ᵀ λ b → ret (a , b)) ≡ each-with a (searchC d n δ i l r)
  below a (ret b)        n δ = refl
  below a (choice i l r) n δ = belowC (decided i δ) a n δ i l r
  below a fail           n δ = refl
  belowC (just false) a n       δ i l r = below a l n δ
  belowC (just true)  a n       δ i l r = below a r n δ
  belowC nothing      a zero    δ i l r = refl
  belowC nothing      a (suc n) δ i l r = trans (joined (below a l n _) (below a r n _)) (sym (each-join a (search n _ l) (search n _ r)))

  each-status : (a : A) (o : Outcome B) → status (each-with a o) ≡ status o
  each-status a (outcome xs s) = refl

  module Whole (u : Tree B) (n₀ : Nat) where
    go  : (t : Tree A) (n : Nat) (δ : Decisions) → n ≤ n₀ → Finished (search n δ (pair t u)) → at-answers (λ ε a → each-with a (search n₀ ε u)) n δ t ≡ search n δ (pair t u)
    goC : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → n ≤ n₀ → Finished (searchC d n δ i (pair l u) (pair r u))
        → at-answersC (λ ε a → each-with a (search n₀ ε u)) d n δ i l r ≡ searchC d n δ i (pair l u) (pair r u)
    go (ret a)        n δ p e = trans (cong (each-with a) (more-fuel u n n₀ δ p (trans (sym (trans (cong status (below a u n δ)) (each-status a (search n δ u)))) e))) (sym (below a u n δ))
    go (choice i l r) n δ p e = goC (decided i δ) n δ i l r p e
    go fail           n δ p e = refl
    goC (just false) n       δ i l r p e = go l n δ p e
    goC (just true)  n       δ i l r p e = go r n δ p e
    goC nothing      zero    δ i l r p ()
    goC nothing      (suc n) δ i l r p e = joined (go l n _ (lower n n₀ p) (both-first (status L) (status R) e)) (go r n _ (lower n n₀ p) (both-second (status L) (status R) e))
      where
      L = search n ((i , false) ∷ δ) (pair l u)
      R = search n ((i , true) ∷ δ) (pair r u)

-- If the search of the pair isn't cut, the whole limit for every second search gives the same,
-- whether that is searched again or once.
again-same : (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) → Finished (search n δ (pair t u)) → again n n δ t u ≡ search n δ (pair t u)
again-same t u n δ e = Whole.go u n t n δ (≤-refl n) e

fixed-same : (t : Tree A) (u : Tree B) → Product.Separate t u → (n : Nat) (δ : Decisions) → Finished (search n δ (pair t u)) → shared-once n n δ t u ≡ pairs n δ t u
fixed-same t u s n δ e = trans (once-is-enough n n δ t u (to-source t u s)) (trans (again-same t u n δ e) (sym (pairs-right t u s n δ)))
