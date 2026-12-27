{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28M, the work of making records, paid from a budget. Each node that is visited costs one,
-- a failure and a split that the fuel can't pay for too. A visit that can't be paid isn't
-- made, and then there is no result, not even a part of one.
module CA28M.Work where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import CA13I.Keys using (known ; insert ; insertB)
open import CA20L.Priced using (Priced ; priced ; beside ; gather ; gatherC)
open import CA22K.Condition using (trimmed ; trimmedC)
open import CA24N.Reach using (size)

private variable
  A B X Y : Set

-- A result, and what is left of the budget
Paid : Set → Set
Paid X = Maybe (X × Nat)

and-then : Paid X → (X → Nat → Paid Y) → Paid Y
and-then (just (x , w)) f = f x w
and-then nothing        f = nothing

------------------------------------------------------------------------
-- The nodes that a walk with this fuel and these decisions visits

visits  : Nat → Decisions → Tree B → Nat
visitsC : Maybe Bool → Nat → Decisions → ID → Tree B → Tree B → Nat
visits n δ (ret b)        = 1
visits n δ (choice i l r) = suc (visitsC (decided i δ) n δ i l r)
visits n δ fail           = 1
visitsC (just false) n       δ i l r = visits n δ l
visitsC (just true)  n       δ i l r = visits n δ r
visitsC nothing      zero    δ i l r = 0
visitsC nothing      (suc n) δ i l r = visits n ((i , false) ∷ δ) l + visits n ((i , true) ∷ δ) r

------------------------------------------------------------------------
-- CA20L's record, within a budget

gather-within  : (Decisions → B → X) → (w n k : Nat) → Decisions → Decisions → Tree B → Paid (Priced X)
gather-withinC : (Decisions → B → X) → Maybe Bool → (w n k : Nat) → Decisions → Decisions → ID → Tree B → Tree B → Paid (Priced X)
gather-within f zero    n k own δ t              = nothing
gather-within f (suc w) n k own δ (ret b)        = just (priced ((k , f own b) ∷ []) k , w)
gather-within f (suc w) n k own δ (choice i l r) = gather-withinC f (decided i δ) w n k own δ i l r
gather-within f (suc w) n k own δ fail           = just (priced [] k , w)
gather-withinC f (just false) w n       k own δ i l r = gather-within f w n k own δ l
gather-withinC f (just true)  w n       k own δ i l r = gather-within f w n k own δ r
gather-withinC f nothing      w zero    k own δ i l r = just (priced [] (suc k) , w)
gather-withinC f nothing      w (suc n) k own δ i l r =
  and-then (gather-within f w n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) l) λ P w₁ →
  and-then (gather-within f w₁ n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) r) λ Q w₂ → just (beside P Q , w₂)

-- The part of a tree that the fuel can reach, and its keys, in one walk
collected : Tree B → List ID → List ID
collected (ret b)        ks = ks
collected (choice i l r) ks = collected r (collected l (insert i ks))
collected fail           ks = ks

survey  : (w n : Nat) → Decisions → Tree B → List ID → Paid (Tree B × List ID)
surveyC : Maybe Bool → (w n : Nat) → Decisions → ID → Tree B → Tree B → List ID → Paid (Tree B × List ID)
survey zero    n δ t              ks = nothing
survey (suc w) n δ (ret b)        ks = just ((ret b , ks) , w)
survey (suc w) n δ (choice i l r) ks = surveyC (decided i δ) w n δ i l r (insert i ks)
survey (suc w) n δ fail           ks = just ((fail , ks) , w)
surveyC (just false) w n       δ i l r ks = and-then (survey w n δ l ks) λ x w₁ → just ((choice i (fst x) fail , snd x) , w₁)
surveyC (just true)  w n       δ i l r ks = and-then (survey w n δ r ks) λ x w₁ → just ((choice i fail (fst x) , snd x) , w₁)
surveyC nothing      w zero    δ i l r ks = just ((choice i fail fail , ks) , w)
surveyC nothing      w (suc n) δ i l r ks =
  and-then (survey w n ((i , false) ∷ δ) l ks) λ x w₁ →
  and-then (survey w₁ n ((i , true) ∷ δ) r (snd x)) λ y w₂ → just ((choice i (fst x) (fst y) , snd y) , w₂)

------------------------------------------------------------------------
-- What a budget buys: the whole result at the price of its visits, or nothing. Nothing comes
-- only if there are more visits than the budget has.

Bought : Paid X → Nat → X → Nat → Set
Bought r w x c = (Σ Nat λ left → (r ≡ just (x , left)) × (c + left ≡ w)) ⊎ ((r ≡ nothing) × (suc w ≤ c))

private
  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  more : (a b c : Nat) → a ≤ b → a ≤ b + c
  more zero    b       c p = tt
  more (suc a) (suc b) c p = more a b c p

  beyond : (a b c : Nat) → b ≤ c → a + b ≤ a + c
  beyond zero    b c p = p
  beyond (suc a) b c p = beyond a b c p

  one-visit : {r : Paid X} {w : Nat} {x : X} {c : Nat} → Bought r w x c → Bought r (suc w) x (suc c)
  one-visit (inl (left , e , s)) = inl (left , e , cong suc s)
  one-visit (inr (e , p))        = inr (e , p)

  mapped : {r : Paid X} {w : Nat} {x : X} {c : Nat} (g : X → Y) → Bought r w x c → Bought (and-then r λ x w → just (g x , w)) w (g x) c
  mapped g (inl (left , refl , s)) = inl (left , refl , s)
  mapped g (inr (refl , p))        = inr (refl , p)

  two : {Z : Set} {r : Paid X} {w : Nat} {x : X} {c : Nat} (s : X → Nat → Paid Y) {y : Y} {d : Nat} (g : X → Y → Z)
      → Bought r w x c → ((w₁ : Nat) → Bought (s x w₁) w₁ y d) → Bought (and-then r λ x w₁ → and-then (s x w₁) λ y w₂ → just (g x y , w₂)) w (g x y) (c + d)
  two {w = w} {x} {c} s {y} {d} g (inl (w₁ , refl , e)) second = by (second w₁)
    where
    by : Bought (s x w₁) w₁ y d → Bought (and-then (s x w₁) λ y w₂ → just (g x y , w₂)) w (g x y) (c + d)
    by (inl (w₂ , q , e′)) = inl (w₂ , cong (λ r → and-then r λ y w₂ → just (g x y , w₂)) q , trans (+-assoc c d w₂) (trans (cong (c +_) e′) e))
    by (inr (q , p))       = inr (cong (λ r → and-then r λ y w₂ → just (g x y , w₂)) q , subst (λ v → suc v ≤ c + d) e (subst (_≤ c + d) (+-suc c w₁) (beyond c (suc w₁) d p)))
  two {w = w} {c = c} s {d = d} g (inr (refl , p)) second = inr (refl , more (suc w) c d p)

gather-bought  : (f : Decisions → B → X) (w n k : Nat) (own δ : Decisions) (t : Tree B) → Bought (gather-within f w n k own δ t) w (gather f n k own δ t) (visits n δ t)
gather-boughtC : (f : Decisions → B → X) (d : Maybe Bool) (w n k : Nat) (own δ : Decisions) (i : ID) (l r : Tree B)
               → Bought (gather-withinC f d w n k own δ i l r) w (gatherC f d n k own δ i l r) (visitsC d n δ i l r)
gather-bought f zero    n k own δ (ret b)        = inr (refl , tt)
gather-bought f zero    n k own δ (choice i l r) = inr (refl , tt)
gather-bought f zero    n k own δ fail           = inr (refl , tt)
gather-bought f (suc w) n k own δ (ret b)        = inl (w , refl , refl)
gather-bought f (suc w) n k own δ (choice i l r) = one-visit (gather-boughtC f (decided i δ) w n k own δ i l r)
gather-bought f (suc w) n k own δ fail           = inl (w , refl , refl)
gather-boughtC f (just false) w n       k own δ i l r = gather-bought f w n k own δ l
gather-boughtC f (just true)  w n       k own δ i l r = gather-bought f w n k own δ r
gather-boughtC f nothing      w zero    k own δ i l r = inl (w , refl , refl)
gather-boughtC f nothing      w (suc n) k own δ i l r =
  two (λ _ w₁ → gather-within f w₁ n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) r) beside
    (gather-bought f w n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) l) (λ w₁ → gather-bought f w₁ n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) r)

survey-bought  : (w n : Nat) (δ : Decisions) (t : Tree B) (ks : List ID) → Bought (survey w n δ t ks) w (trimmed n δ t , collected (trimmed n δ t) ks) (visits n δ t)
survey-boughtC : (d : Maybe Bool) (w n : Nat) (δ : Decisions) (i : ID) (l r : Tree B) (ks : List ID)
               → Bought (surveyC d w n δ i l r (insert i ks)) w (trimmedC d n δ i l r , collected (trimmedC d n δ i l r) ks) (visitsC d n δ i l r)
survey-bought zero    n δ (ret b)        ks = inr (refl , tt)
survey-bought zero    n δ (choice i l r) ks = inr (refl , tt)
survey-bought zero    n δ fail           ks = inr (refl , tt)
survey-bought (suc w) n δ (ret b)        ks = inl (w , refl , refl)
survey-bought (suc w) n δ (choice i l r) ks = one-visit (survey-boughtC (decided i δ) w n δ i l r ks)
survey-bought (suc w) n δ fail           ks = inl (w , refl , refl)
survey-boughtC (just false) w n       δ i l r ks = mapped (λ x → choice i (fst x) fail , snd x) (survey-bought w n δ l (insert i ks))
survey-boughtC (just true)  w n       δ i l r ks = mapped (λ x → choice i fail (fst x) , snd x) (survey-bought w n δ r (insert i ks))
survey-boughtC nothing      w zero    δ i l r ks = inl (w , refl , refl)
survey-boughtC nothing      w (suc n) δ i l r ks =
  two (λ x w₁ → survey w₁ n ((i , true) ∷ δ) r (snd x)) (λ x y → choice i (fst x) (fst y) , snd y)
    (survey-bought w n ((i , false) ∷ δ) l (insert i ks)) (λ w₁ → survey-bought w₁ n ((i , true) ∷ δ) r _)

------------------------------------------------------------------------
-- All keys are collected, and there are no more of them than nodes were visited.

private
  sameID-refl : (i : ID) → sameID i i ≡ true
  sameID-refl []          = refl
  sameID-refl (false ∷ i) = sameID-refl i
  sameID-refl (true ∷ i)  = sameID-refl i

  or-true : (b : Bool) → (b || true) ≡ true
  or-true true  = refl
  or-true false = refl

  inserted : (i : ID) (ks : List ID) → known i (insert i ks) ≡ true
  inserted i ks = by (known i ks) refl
    where
    by : (b : Bool) → known i ks ≡ b → known i (insertB b i ks) ≡ true
    by true  e = e
    by false e = cong (_|| known i ks) (sameID-refl i)

  stays : (i j : ID) (ks : List ID) → known i ks ≡ true → known i (insert j ks) ≡ true
  stays i j ks e = by (known j ks)
    where
    by : (b : Bool) → known i (insertB b j ks) ≡ true
    by true  = e
    by false = trans (cong (sameID i j ||_) e) (or-true (sameID i j))

  collected-stays : (i : ID) (t : Tree B) (ks : List ID) → known i ks ≡ true → known i (collected t ks) ≡ true
  collected-stays i (ret b)        ks e = e
  collected-stays i (choice j l r) ks e = collected-stays i r _ (collected-stays i l _ (stays i j ks e))
  collected-stays i fail           ks e = e

collected-all : (t : Tree B) (ks : List ID) (i : ID) → i occurs-in t → known i (collected t ks) ≡ true
collected-all (ret b)        ks i ()
collected-all (choice j l r) ks i (inl refl)    = collected-stays i r _ (collected-stays i l _ (inserted i ks))
collected-all (choice j l r) ks i (inr (inl o)) = collected-stays i r _ (collected-all l _ i o)
collected-all (choice j l r) ks i (inr (inr o)) = collected-all r _ i o
collected-all fail           ks i ()

private
  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  then-more : (s v a b : Nat) → s ≤ v + a → a ≤ b → s ≤ v + b
  then-more s v a b p q = ≤-trans s (v + a) (v + b) p (beyond v a b q)

  one-more : (a : Nat) → a ≤ suc a
  one-more zero    = tt
  one-more (suc a) = one-more a

  one-key : (i : ID) (ks : List ID) → size (insert i ks) ≤ suc (size ks)
  one-key i ks = by (known i ks)
    where
    by : (b : Bool) → size (insertB b i ks) ≤ suc (size ks)
    by true  = one-more (size ks)
    by false = ≤-refl (size ks)

few-keys  : (n : Nat) (δ : Decisions) (t : Tree B) (ks : List ID) → size (collected (trimmed n δ t) ks) ≤ visits n δ t + size ks
few-keysC : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree B) (ks : List ID) → size (collected (trimmedC d n δ i l r) ks) ≤ visitsC d n δ i l r + suc (size ks)
few-keys n δ (ret b)        ks = one-more (size ks)
few-keys n δ (choice i l r) ks = subst (size (collected (trimmed n δ (choice i l r)) ks) ≤_) (+-suc (visitsC (decided i δ) n δ i l r) (size ks)) (few-keysC (decided i δ) n δ i l r ks)
few-keys n δ fail           ks = one-more (size ks)
few-keysC (just false) n       δ i l r ks = then-more (size (collected (trimmed n δ l) (insert i ks))) (visits n δ l) (size (insert i ks)) (suc (size ks)) (few-keys n δ l (insert i ks)) (one-key i ks)
few-keysC (just true)  n       δ i l r ks = then-more (size (collected (trimmed n δ r) (insert i ks))) (visits n δ r) (size (insert i ks)) (suc (size ks)) (few-keys n δ r (insert i ks)) (one-key i ks)
few-keysC nothing      zero    δ i l r ks = one-key i ks
few-keysC nothing      (suc n) δ i l r ks = subst (size (collected R below) ≤_) shuffled
  (then-more (size (collected R below)) b (size below) (a + suc (size ks)) (few-keys n ((i , true) ∷ δ) r below)
    (then-more (size below) a (size (insert i ks)) (suc (size ks)) (few-keys n ((i , false) ∷ δ) l (insert i ks)) (one-key i ks)))
  where
  L = trimmed n ((i , false) ∷ δ) l
  R = trimmed n ((i , true) ∷ δ) r
  a = visits n ((i , false) ∷ δ) l
  b = visits n ((i , true) ∷ δ) r
  below = collected L (insert i ks)
  +-comm : (a b : Nat) → a + b ≡ b + a
  +-comm zero    zero    = refl
  +-comm zero    (suc b) = cong suc (+-comm zero b)
  +-comm (suc a) b       = trans (cong suc (+-comm a b)) (sym (+-suc b a))
  shuffled : b + (a + suc (size ks)) ≡ (a + b) + suc (size ks)
  shuffled = trans (sym (+-assoc b a _)) (cong (_+ suc (size ks)) (+-comm b a))
