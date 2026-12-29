{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34F, about lists: if a function takes the members of a list into another list, and no more than q
-- of them to the same place, then the list is at most q times as long as the other one. And: a list
-- without repetition is no longer than one into which a function takes it without joining two.
module CA34F.Fibres where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; unique ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (+-comm ; +-assoc ; more)
open import CA15C.Finite using (Once ; size ; inl≢inr)
open import CA23S.Lists using (no-longer)

private variable
  A B : Set

both-more : (a b c e : Nat) → a ≤ b → c ≤ e → a + c ≤ b + e
both-more zero    b       c e _ m = ≤-trans c e (b + e) m (more b e)
both-more (suc a) (suc b) c e l m = both-more a b c e l m

-- No member is there twice. Unlike `Once` this says nothing of equations.
Apart : List A → Set
Apart []       = ⊤
Apart (x ∷ xs) = (x ∈ xs → ⊥) × Apart xs

apart : (xs : List A) → Once xs → Apart xs
apart []       _ = tt
apart (x ∷ xs) o = (λ m → inl≢inr (o x (inl refl) (inr m))) , apart xs (λ a p q → inr-same′ (o a (inr p) (inr q)))
  where
  inr-same′ : {P Q : Set} {p q : Q} → _≡_ {A = P ⊎ Q} (inr p) (inr q) → p ≡ q
  inr-same′ {p = p} e = cong (λ { (inl _) → p ; (inr r) → r }) e

------------------------------------------------------------------------
-- 1. A function that joins no two

module _ (d : Discrete A) where

  private
    first-of : (x : A) (xs : List A) → (x ∈ xs → ⊥) → Once xs → Once (x ∷ xs)
    first-of x xs n o a (inl p) (inl q) = cong inl (unique d p q)
    first-of x xs n o a (inl p) (inr m) = ⊥-elim (n (subst (_∈ xs) (sym p) m))
    first-of x xs n o a (inr m) (inl p) = ⊥-elim (n (subst (_∈ xs) (sym p) m))
    first-of x xs n o a (inr m) (inr k) = cong inr (o a m k)

  once : (xs : List A) → Apart xs → Once xs
  once []       _       = λ _ ()
  once (x ∷ xs) (n , h) = first-of x xs n (once xs h)

  module _ (g : B → A) where

    private
      images : List B → List A
      images []       = []
      images (b ∷ bs) = g b ∷ images bs

      as-many : (bs : List B) → size (images bs) ≡ size bs
      as-many []       = refl
      as-many (b ∷ bs) = cong suc (as-many bs)

      comes-from : (bs : List B) (a : A) → a ∈ images bs → Σ B λ b → (b ∈ bs) × (g b ≡ a)
      comes-from (b ∷ bs) a (inl e) = b , inl refl , e
      comes-from (b ∷ bs) a (inr m) = let c , k , e = comes-from bs a m in c , inr k , e

      images-apart : (bs : List B) → Apart bs → ((b c : B) → b ∈ bs → c ∈ bs → g b ≡ g c → b ≡ c) → Apart (images bs)
      images-apart []       _       _ = tt
      images-apart (b ∷ bs) (n , h) i = (λ m → let c , k , e = comes-from bs (g b) m in n (subst (_∈ bs) (i c b (inr k) (inl refl) e) k))
                                      , images-apart bs h λ c e k l → i c e (inr k) (inr l)

    into : (bs : List B) (as : List A) → Apart bs → ((b : B) → b ∈ bs → g b ∈ as) → ((b c : B) → b ∈ bs → c ∈ bs → g b ≡ g c → b ≡ c) → size bs ≤ size as
    into bs as h f i = subst (_≤ size as) (as-many bs)
      (no-longer (images bs) as (once (images bs) (images-apart bs h i)) λ a m → let b , k , e = comes-from bs a m in subst (_∈ as) e (f b k))

------------------------------------------------------------------------
-- 2. At most q for each place

module _ (d : Discrete A) (f : B → A) where

  private
    put : (b : B) {P : Set} → Dec P → List B × List B → List B × List B
    put b (yes _) (s , r) = b ∷ s , r
    put b (no _)  (s , r) = s , b ∷ r

  -- Those that go to p, and the others
  parted : A → List B → List B × List B
  parted p []       = [] , []
  parted p (b ∷ bs) = put b (d (f b) p) (parted p bs)

  at-place : A → List B → List B
  at-place p bs = fst (parted p bs)

  private
    elsewhere : A → List B → List B
    elsewhere p bs = snd (parted p bs)

    plus-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
    plus-suc m n = trans (+-comm m (suc n)) (cong suc (+-comm n m))

    in-all : (p : A) (bs : List B) → size (at-place p bs) + size (elsewhere p bs) ≡ size bs
    in-all p []       = refl
    in-all p (b ∷ bs) = by (d (f b) p)
      where
      by : (h : Dec (f b ≡ p)) → size (fst (put b h (parted p bs))) + size (snd (put b h (parted p bs))) ≡ suc (size bs)
      by (yes _) = cong suc (in-all p bs)
      by (no _)  = trans (plus-suc (size (at-place p bs)) (size (elsewhere p bs))) (cong suc (in-all p bs))

    others : (p : A) (bs : List B) (b : B) → b ∈ elsewhere p bs → (b ∈ bs) × (f b ≡ p → ⊥)
    others p (c ∷ bs) b = by (d (f c) p)
      where
      by : (h : Dec (f c ≡ p)) → b ∈ snd (put c h (parted p bs)) → (b ∈ (c ∷ bs)) × (f b ≡ p → ⊥)
      by (yes _) m       = let k , n = others p bs b m in inr k , n
      by (no n)  (inl e) = inl e , subst (λ b → f b ≡ p → ⊥) e n
      by (no _)  (inr m) = let k , n = others p bs b m in inr k , n

    -- Nothing is added to another place when some are taken out.
    still-few : (p r : A) (bs : List B) → size (at-place r (elsewhere p bs)) ≤ size (at-place r bs)
    still-few p r []       = tt
    still-few p r (b ∷ bs) = by (d (f b) p) (d (f b) r)
      where
      one-more : (h : Dec (f b ≡ r)) → size (fst (put b h (parted r (elsewhere p bs)))) ≤ size (fst (put b h (parted r bs)))
      one-more (yes _) = still-few p r bs
      one-more (no _)  = still-few p r bs
      not-less : (h : Dec (f b ≡ r)) → size (at-place r bs) ≤ size (fst (put b h (parted r bs)))
      not-less (yes _) = more 1 (size (at-place r bs))
      not-less (no _)  = more 0 (size (at-place r bs))
      by : (h : Dec (f b ≡ p)) → Dec (f b ≡ r) → size (at-place r (snd (put b h (parted p bs)))) ≤ size (at-place r (b ∷ bs))
      by (yes _) _ = ≤-trans (size (at-place r (elsewhere p bs))) (size (at-place r bs)) (size (at-place r (b ∷ bs))) (still-few p r bs) (not-less (d (f b) r))
      by (no _)  _ = one-more (d (f b) r)

  at-most-each : (q : Nat) (ps : List A) (bs : List B) → ((b : B) → b ∈ bs → f b ∈ ps) → ((p : A) → p ∈ ps → size (at-place p bs) ≤ q) → size bs ≤ size ps * q
  at-most-each q []       []       h l = tt
  at-most-each q []       (b ∷ bs) h l = ⊥-elim (h b (inl refl))
  at-most-each q (p ∷ ps) bs       h l = subst (_≤ q + size ps * q) (in-all p bs)
    (both-more (size (at-place p bs)) q (size (elsewhere p bs)) (size ps * q) (l p (inl refl))
      (at-most-each q ps (elsewhere p bs)
        (λ b m → let k , n = others p bs b m in not-first b n (h b k))
        λ r m → ≤-trans (size (at-place r (elsewhere p bs))) (size (at-place r bs)) q (still-few p r bs) (l r (inr m))))
    where
    not-first : (b : B) → (f b ≡ p → ⊥) → f b ∈ (p ∷ ps) → f b ∈ ps
    not-first b n (inl e) = ⊥-elim (n (sym e))
    not-first b n (inr m) = m

  -- What is known of those that go to p
  there : (p : A) (bs : List B) (b : B) → b ∈ at-place p bs → (b ∈ bs) × (f b ≡ p)
  there p (c ∷ bs) b = by (d (f c) p)
    where
    by : (h : Dec (f c ≡ p)) → b ∈ fst (put c h (parted p bs)) → (b ∈ (c ∷ bs)) × (f b ≡ p)
    by (yes e) (inl g) = inl g , subst (λ b → f b ≡ p) g e
    by (yes _) (inr m) = let k , e = there p bs b m in inr k , e
    by (no _)  m       = let k , e = there p bs b m in inr k , e

  there-apart : (p : A) (bs : List B) → Apart bs → Apart (at-place p bs)
  there-apart p []       _       = tt
  there-apart p (b ∷ bs) (n , h) = by (d (f b) p)
    where
    by : (h : Dec (f b ≡ p)) → Apart (fst (put b h (parted p bs)))
    by (yes _) = (λ m → n (fst (there p bs b m))) , there-apart p bs h
    by (no _)  = there-apart p bs h

------------------------------------------------------------------------
-- 3. All pairs from two lists

private
  with-each : A → List B → List (A × B) → List (A × B)
  with-each a []       rest = rest
  with-each a (b ∷ bs) rest = (a , b) ∷ with-each a bs rest

pairs : List A → List B → List (A × B)
pairs []       bs = []
pairs (a ∷ as) bs = with-each a bs (pairs as bs)

pairs-size : (as : List A) (bs : List B) → size (pairs as bs) ≡ size as * size bs
pairs-size []       bs = refl
pairs-size (a ∷ as) bs = trans (with-size bs) (cong (size bs +_) (pairs-size as bs))
  where
  with-size : (cs : List _) → size (with-each a cs (pairs as bs)) ≡ size cs + size (pairs as bs)
  with-size []       = refl
  with-size (c ∷ cs) = cong suc (with-size cs)

private
  with-from : (a : A) (cs : List B) (rest : List (A × B)) (x : A × B) → x ∈ with-each a cs rest → ((fst x ≡ a) × (snd x ∈ cs)) ⊎ (x ∈ rest)
  with-from a []       rest x m       = inr m
  with-from a (c ∷ cs) rest x (inl refl) = inl (refl , inl refl)
  with-from a (c ∷ cs) rest x (inr m) = wider (with-from a cs rest x m)
    where
    wider : ((fst x ≡ a) × (snd x ∈ cs)) ⊎ (x ∈ rest) → ((fst x ≡ a) × (snd x ∈ (c ∷ cs))) ⊎ (x ∈ rest)
    wider (inl (e , k)) = inl (e , inr k)
    wider (inr k)       = inr k

pairs-from : (as : List A) (bs : List B) (x : A × B) → x ∈ pairs as bs → (fst x ∈ as) × (snd x ∈ bs)
pairs-from (a ∷ as) bs x m = by (with-from a bs (pairs as bs) x m)
  where
  by : ((fst x ≡ a) × (snd x ∈ bs)) ⊎ (x ∈ pairs as bs) → (fst x ∈ (a ∷ as)) × (snd x ∈ bs)
  by (inl (e , k)) = inl (sym e) , k
  by (inr k)       = let l , n = pairs-from as bs x k in inr l , n

pairs-apart : (as : List A) (bs : List B) → Apart as → Apart bs → Apart (pairs as bs)
pairs-apart []       bs _       _ = tt
pairs-apart (a ∷ as) bs (n , h) k = go bs k
  where
  go : (cs : List _) → Apart cs → Apart (with-each a cs (pairs as bs))
  go []       _       = pairs-apart as bs h k
  go (c ∷ cs) (m , l) = (λ i → by (with-from a cs (pairs as bs) (a , c) i)) , go cs l
    where
    by : ((a ≡ a) × (c ∈ cs)) ⊎ ((a , c) ∈ pairs as bs) → ⊥
    by (inl (_ , i)) = m i
    by (inr i)       = n (fst (pairs-from as bs (a , c) i))
