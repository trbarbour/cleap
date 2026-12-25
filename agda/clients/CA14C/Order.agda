{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14C, the ordered result. With fuel for every draw, the search returns the
-- models in their order and is exhausted. With one unit less it returns nothing.
module CA14C.Order where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths

private variable
  A B C : Set

each-map : (f : A → B) (g : B → List C) (xs : List A) → each (map f xs) g ≡ each xs (λ x → g (f x))
each-map f g []       = refl
each-map f g (x ∷ xs) = cong (g (f x) ++_) (each-map f g xs)

private
  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

each-++ : (g : A → List B) (xs ys : List A) → each (xs ++ ys) g ≡ each xs g ++ each ys g
each-++ g []       ys = refl
each-++ g (x ∷ xs) ys = trans (cong (g x ++_) (each-++ g xs ys)) (sym (++-assoc (g x) (each xs g) (each ys g)))

private
  joined : {o o′ p p′ : Outcome A} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  joined refl refl = refl

  with-answers : {xs ys : List A} {s : Status} → xs ≡ ys → outcome xs s ≡ outcome ys s
  with-answers refl = refl

  appended : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  appended refl refl = refl

------------------------------------------------------------------------
-- The draws before any tree that chooses nothing itself

each-row : (n : Nat) (found : Bits (suc n) → List A)
         → each (rows n) (λ ρ → found (false , ρ)) ++ each (rows n) (λ ρ → found (true , ρ)) ≡ each (rows (suc n)) found
each-row n found = sym (trans (each-++ found (map (false ,_) (rows n)) _)
  (appended (each-map (false ,_) found (rows n)) (each-map (true ,_) found (rows n))))

search-draw : (n f : Nat) (δ : Decisions) (ks : Keys n) (k : Bits n → Tree A) (found : Bits n → List A)
            → Distinct n ks → Undecided n δ ks
            → ((f : Nat) (δ : Decisions) (ρ : Bits n) → search f δ (k ρ) ≡ outcome (found ρ) exhausted)
            → n ≤ f → search f δ (draw n ks k) ≡ outcome (each (rows n) found) exhausted
search-draw zero    f       δ _        k found d       u       e p = trans (e f δ tt) (with-answers (nil (found tt)))
  where
  nil : (xs : List _) → xs ≡ xs ++ []
  nil []       = refl
  nil (x ∷ xs) = cong (x ∷_) (nil xs)
search-draw {A} (suc n) (suc f) δ (i , is) k found (a , d) (u , w) e p = trans
  (cong (λ c → searchC c (suc f) δ i (draw n is λ ρ → k (false , ρ)) (draw n is λ ρ → k (true , ρ))) u)
  (trans (joined (side false) (side true)) (with-answers (each-row n found)))
  where
  side : (b : Bool) → search f ((i , b) ∷ δ) (draw n is λ ρ → k (b , ρ)) ≡ outcome (each (rows n) λ ρ → found (b , ρ)) exhausted
  side b = search-draw n f ((i , b) ∷ δ) is _ _ d (still-undecided n i b δ is a w) (λ f δ ρ → e f δ (b , ρ)) p

-- With too little fuel every path is cut before its last draw. The rest isn't looked at.
search-short : (n f : Nat) (δ : Decisions) (ks : Keys n) (k : Bits n → Tree A)
             → Distinct n ks → Undecided n δ ks → suc f ≤ n → search f δ (draw n ks k) ≡ outcome [] cut
search-short (suc n) zero    δ (i , is) k (a , d) (u , w) p =
  cong (λ c → searchC c zero δ i (draw n is λ ρ → k (false , ρ)) (draw n is λ ρ → k (true , ρ))) u
search-short (suc n) (suc f) δ (i , is) k (a , d) (u , w) p = trans
  (cong (λ c → searchC c (suc f) δ i (draw n is λ ρ → k (false , ρ)) (draw n is λ ρ → k (true , ρ))) u)
  (joined (side false) (side true))
  where
  side : (b : Bool) → search f ((i , b) ∷ δ) (draw n is λ ρ → k (b , ρ)) ≡ outcome [] cut
  side b = search-short n f ((i , b) ∷ δ) is _ d (still-undecided n i b δ is a w) p

------------------------------------------------------------------------
-- The programs

tested : (n : Nat) (gs : Guards n) (ρ : Bits n) (w : A) (f : Nat) (δ : Decisions)
       → search f δ (test n gs ρ (ret w)) ≡ outcome (keep-if (satisfies n gs ρ) w []) exhausted
tested n []       ρ w f δ = refl
tested n (g ∷ gs) ρ w f δ with check n ρ g
... | true  = tested n gs ρ w f δ
... | false = refl

each-kept : (p : A → Bool) (g : A → B) (xs : List A) → each xs (λ x → keep-if (p x) (g x) []) ≡ map g (select p xs)
each-kept p g []       = refl
each-kept p g (x ∷ xs) with p x
... | true  = cong (g x ∷_) (each-kept p g xs)
... | false = each-kept p g xs

module _ (n : Nat) (δ : Decisions) (ks : Keys n) (d : Distinct n ks) (u : Undecided n δ ks) (gs : Guards n) (g : Bits n → A) where

  -- Order, repetitions and status
  ordered : (f : Nat) → n ≤ f → search f δ (program n ks gs g) ≡ outcome (map g (models n gs)) exhausted
  ordered f p = trans (search-draw n f δ ks _ _ d u (λ f δ ρ → tested n gs ρ (g ρ) f δ) p)
    (with-answers (each-kept (satisfies n gs) g (rows n)))

  -- Nothing between: below `n` the result is the same for every conjunction.
  short : (f : Nat) → suc f ≤ n → search f δ (program n ks gs g) ≡ outcome [] cut
  short f = search-short n f δ ks _ d u
