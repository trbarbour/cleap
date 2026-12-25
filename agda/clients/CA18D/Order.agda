{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18D, the ordered result for any keys and any earlier decisions. With one unit for
-- each different open key the search returns the consistent models, in the order of all rows,
-- and is exhausted. With less it returns nothing and is cut.
module CA18D.Order where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths
open import CA14C.Order using (each-++ ; each-map ; each-kept ; tested)
open import CA14C.Contract using (≤-or-more ; at-fuel)
open import CA18D.Word
open import CA18D.Paths

private variable
  A B C : Set

private
  joined : {o o′ p p′ : Outcome A} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  joined refl refl = refl

  with-answers : {xs ys : List A} {s : Status} → xs ≡ ys → outcome xs s ≡ outcome ys s
  with-answers refl = refl

  appended : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  appended refl refl = refl

  -- `s` is the set of keys that `δ` has decided.
  Shut : (ID → Bool) → Decisions → Set
  Shut s δ = (j : ID) → s j ≡ shut δ j

  shut-next : {s : ID → Bool} (δ : Decisions) (i : ID) (b : Bool) → Shut s δ → Shut (λ j → sameID j i || s j) ((i , b) ∷ δ)
  shut-next δ i b e j = trans (cong (sameID j i ||_) (e j)) (sym (shut-more i b δ j))

------------------------------------------------------------------------
-- The rows in the order in which the draws produce them

walk  : (n : Nat) → Decisions → Keys n → List (Bits n)
walkC : Maybe Bool → (n : Nat) → Decisions → ID → Keys n → List (Bits (suc n))
walk zero    δ _        = tt ∷ []
walk (suc n) δ (i , is) = walkC (decided i δ) n δ i is
walkC (just b) n δ i is = map (b ,_) (walk n δ is)
walkC nothing  n δ i is = map (false ,_) (walk n ((i , false) ∷ δ) is) ++ map (true ,_) (walk n ((i , true) ∷ δ) is)

module _ {A : Set} where

  private
    Leaves : (n : Nat) → (Bits n → Tree A) → (Bits n → List A) → Set
    Leaves n k found = (f : Nat) (δ : Decisions) (ρ : Bits n) → search f δ (k ρ) ≡ outcome (found ρ) exhausted

    cost : (n : Nat) → (ID → Bool) → Keys n → Nat
    cost n s ks = length (open-keys n s ks)

    costC : Bool → (n : Nat) → (ID → Bool) → ID → Keys n → Nat
    costC b n s i is = length (open-keysC b n s i is)

  -- Any tree after the draws that chooses nothing itself
  search-draw : (n f : Nat) (δ : Decisions) (s : ID → Bool) → Shut s δ → (ks : Keys n) (k : Bits n → Tree A) (found : Bits n → List A)
              → Leaves n k found → cost n s ks ≤ f → search f δ (draw n ks k) ≡ outcome (each (walk n δ ks) found) exhausted
  search-draw zero    f δ s h _        k found e p = trans (e f δ tt) (with-answers (nil (found tt)))
    where
    nil : (xs : List A) → xs ≡ xs ++ []
    nil []       = refl
    nil (x ∷ xs) = cong (x ∷_) (nil xs)
  search-draw (suc n) f δ s h (i , is) k found e p = go (decided i δ) refl f (subst (λ c → costC c n s i is ≤ f) (h i) p)
    where
    go : (m : Maybe Bool) → decided i δ ≡ m → (f : Nat) → costC (known m) n s i is ≤ f
       → searchC m f δ i (draw n is λ ρ → k (false , ρ)) (draw n is λ ρ → k (true , ρ)) ≡ outcome (each (walkC m n δ i is) found) exhausted
    go (just false) u f       p = trans (search-draw n f δ s h is _ _ (λ f δ ρ → e f δ (false , ρ)) p) (with-answers (sym (each-map (false ,_) found (walk n δ is))))
    go (just true)  u f       p = trans (search-draw n f δ s h is _ _ (λ f δ ρ → e f δ (true , ρ)) p) (with-answers (sym (each-map (true ,_) found (walk n δ is))))
    go nothing      u (suc f) p = trans (joined (side false) (side true)) (with-answers (sym (trans (each-++ found (map (false ,_) (walk n ((i , false) ∷ δ) is)) _)
      (appended (each-map (false ,_) found (walk n ((i , false) ∷ δ) is)) (each-map (true ,_) found (walk n ((i , true) ∷ δ) is))))))
      where
      side : (b : Bool) → search f ((i , b) ∷ δ) (draw n is λ ρ → k (b , ρ)) ≡ outcome (each (walk n ((i , b) ∷ δ) is) λ ρ → found (b , ρ)) exhausted
      side b = search-draw n f ((i , b) ∷ δ) _ (shut-next δ i b h) is _ _ (λ f δ ρ → e f δ (b , ρ)) p

  -- With less fuel every path is cut at an open key. What follows the draws isn't looked at.
  search-short : (n f : Nat) (δ : Decisions) (s : ID → Bool) → Shut s δ → (ks : Keys n) (k : Bits n → Tree A)
               → suc f ≤ cost n s ks → search f δ (draw n ks k) ≡ outcome [] cut
  search-short (suc n) f δ s h (i , is) k p = go (decided i δ) refl f (subst (λ c → suc f ≤ costC c n s i is) (h i) p)
    where
    go : (m : Maybe Bool) → decided i δ ≡ m → (f : Nat) → suc f ≤ costC (known m) n s i is
       → searchC m f δ i (draw n is λ ρ → k (false , ρ)) (draw n is λ ρ → k (true , ρ)) ≡ outcome [] cut
    go (just false) u f       p = search-short n f δ s h is _ p
    go (just true)  u f       p = search-short n f δ s h is _ p
    go nothing      u zero    p = refl
    go nothing      u (suc f) p = joined (side false) (side true)
      where
      side : (b : Bool) → search f ((i , b) ∷ δ) (draw n is λ ρ → k (b , ρ)) ≡ outcome [] cut
      side b = search-short n f ((i , b) ∷ δ) _ (shut-next δ i b h) is _ p

------------------------------------------------------------------------
-- That order is the order of all rows, with the inconsistent ones left out.

select-cong : {p q : A → Bool} → ((x : A) → p x ≡ q x) → (xs : List A) → select p xs ≡ select q xs
select-cong         e []       = refl
select-cong {q = q} e (x ∷ xs) = trans (cong (λ b → keep-if b x _) (e x)) (cong (keep-if (q x) x) (select-cong e xs))

select-++ : (p : A → Bool) (xs ys : List A) → select p (xs ++ ys) ≡ select p xs ++ select p ys
select-++ p []       ys = refl
select-++ p (x ∷ xs) ys with p x
... | true  = cong (x ∷_) (select-++ p xs ys)
... | false = select-++ p xs ys

select-map : (p : B → Bool) (f : A → B) (xs : List A) → select p (map f xs) ≡ map f (select (λ x → p (f x)) xs)
select-map p f []       = refl
select-map p f (x ∷ xs) with p (f x)
... | true  = cong (f x ∷_) (select-map p f xs)
... | false = select-map p f xs

select-none : (xs : List A) → select (λ _ → false) xs ≡ []
select-none []       = refl
select-none (x ∷ xs) = select-none xs

private
  -- Two tests that accept the same are the same test.
  bool-ext : (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
  bool-ext true  b f g = sym (f refl)
  bool-ext false true  f g = g refl
  bool-ext false false f g = refl

  open _≅_

  test-fits : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → consistent n δ ks ρ ≡ true → Fits n δ ks ρ
  test-fits n δ ks ρ e = fits← n δ ks ρ (to (consistent≅ n δ ks ρ) e)
  fits-test : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → Fits n δ ks ρ → consistent n δ ks ρ ≡ true
  fits-test n δ ks ρ p = from (consistent≅ n δ ks ρ) (fits→ n δ ks ρ p)

  halves : (n : Nat) (p : Bits (suc n) → Bool)
         → select p (rows (suc n)) ≡ map (false ,_) (select (λ ρ → p (false , ρ)) (rows n)) ++ map (true ,_) (select (λ ρ → p (true , ρ)) (rows n))
  halves n p = trans (select-++ p (map (false ,_) (rows n)) _) (appended (select-map p (false ,_) (rows n)) (select-map p (true ,_) (rows n)))

walk-fitting : (n : Nat) (δ : Decisions) (ks : Keys n) → walk n δ ks ≡ fitting n δ ks
walk-fitting zero    δ _        = refl
walk-fitting (suc n) δ (i , is) = go (decided i δ) refl
  where
  meets : Bool → Bits n → Bool
  meets b ρ = consistent (suc n) δ (i , is) (b , ρ)

  fits-at : {m : Maybe Bool} → decided i δ ≡ m → (b : Bool) (ρ : Bits n) → meets b ρ ≡ true → FitsC m n δ i is b ρ
  fits-at u b ρ e = subst (λ m → FitsC m n δ i is b ρ) u (test-fits (suc n) δ (i , is) (b , ρ) e)
  at-fits : {m : Maybe Bool} → decided i δ ≡ m → (b : Bool) (ρ : Bits n) → FitsC m n δ i is b ρ → meets b ρ ≡ true
  at-fits u b ρ p = fits-test (suc n) δ (i , is) (b , ρ) (subst (λ m → FitsC m n δ i is b ρ) (sym u) p)

  -- The bit that was decided, and the other one
  kept : (b : Bool) → decided i δ ≡ just b → map (b ,_) (walk n δ is) ≡ map (b ,_) (select (meets b) (rows n))
  kept b u = cong (map (b ,_)) (trans (walk-fitting n δ is) (select-cong (λ ρ → bool-ext _ _
    (λ e → at-fits u b ρ (refl , test-fits n δ is ρ e)) (λ e → fits-test n δ is ρ (snd (fits-at u b ρ e)))) (rows n)))
  lost : (b c : Bool) → (c ≡ b → ⊥) → decided i δ ≡ just c → map (b ,_) (select (meets b) (rows n)) ≡ []
  lost b c ne u = cong (map (b ,_)) (trans (select-cong (λ ρ → bool-ext _ false (λ e → ⊥-elim (ne (fst (fits-at u b ρ e)))) (λ ())) (rows n)) (select-none (rows n)))
  -- A bit of an open key
  drawn : (b : Bool) → decided i δ ≡ nothing → map (b ,_) (walk n ((i , b) ∷ δ) is) ≡ map (b ,_) (select (meets b) (rows n))
  drawn b u = cong (map (b ,_)) (trans (walk-fitting n ((i , b) ∷ δ) is) (select-cong (λ ρ → bool-ext _ _
    (λ e → at-fits u b ρ (test-fits n ((i , b) ∷ δ) is ρ e)) (λ e → fits-test n ((i , b) ∷ δ) is ρ (fits-at u b ρ e))) (rows n)))

  nil : (xs : List (Bits (suc n))) → xs ≡ xs ++ []
  nil []       = refl
  nil (x ∷ xs) = cong (x ∷_) (nil xs)

  go : (m : Maybe Bool) → decided i δ ≡ m → walkC m n δ i is ≡ fitting (suc n) δ (i , is)
  go (just false) u = trans (trans (kept false u) (trans (nil _) (appended refl (sym (lost true false (λ ()) u))))) (sym (halves n _))
  go (just true)  u = trans (trans (kept true u) (appended (sym (lost false true (λ ()) u)) refl)) (sym (halves n _))
  go nothing      u = trans (appended (drawn false u) (drawn true u)) (sym (halves n _))

------------------------------------------------------------------------
-- The programs

-- The rows that satisfy the conjunction and are consistent, in the order of all rows
consistent-models : (n : Nat) → Decisions → Keys n → Guards n → List (Bits n)
consistent-models n δ ks gs = select (consistent n δ ks) (models n gs)

select-swap : (p q : A → Bool) (xs : List A) → select p (select q xs) ≡ select q (select p xs)
select-swap p q []       = refl
select-swap {A} p q (x ∷ xs) = go (p x) (q x) refl refl
  where
  one-step : {r : A → Bool} {b : Bool} (ys : List A) → r x ≡ b → select r (x ∷ ys) ≡ keep-if b x (select r ys)
  one-step ys e = cong (λ b → keep-if b x _) e
  go : (a b : Bool) → p x ≡ a → q x ≡ b → select p (keep-if (q x) x (select q xs)) ≡ select q (keep-if (p x) x (select p xs))
  go a b u v = trans (cong (λ b → select p (keep-if b x (select q xs))) v) (trans (at a b u v) (sym (cong (λ a → select q (keep-if a x (select p xs))) u)))
    where
    at : (a b : Bool) → p x ≡ a → q x ≡ b → select p (keep-if b x (select q xs)) ≡ select q (keep-if a x (select p xs))
    at true  true  u v = trans (one-step (select q xs) u) (trans (cong (x ∷_) (select-swap p q xs)) (sym (one-step (select p xs) v)))
    at true  false u v = trans (select-swap p q xs) (sym (one-step (select p xs) v))
    at false true  u v = trans (one-step (select q xs) u) (select-swap p q xs)
    at false false u v = select-swap p q xs

module _ (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) where

  -- Each one once
  listed : (ρ : Bits n) → ρ ∈ consistent-models n δ ks gs ≅ Consistent n δ ks ρ × Sat n ρ gs
  listed ρ = select-in (consistent n δ ks) (models n gs) ρ ∘≅ ×≅ (models-once n gs ρ) (consistent≅ n δ ks ρ) ∘≅
    iso (λ { (s , c) → c , s }) (λ { (c , s) → s , c }) (λ _ → refl) (λ _ → refl)

  -- The positions of the list are the paths.
  positions : (ρ : Bits n) → Derivation δ (program n ks gs λ ρ → ρ) ρ ≅ ρ ∈ consistent-models n δ ks gs
  positions ρ = row-path n δ ks gs ρ ∘≅ iso (from (listed ρ)) (to (listed ρ)) (to-from (listed ρ)) (from-to (listed ρ))
    where open _≅_

  module _ {A : Set} (g : Bits n → A) where

    -- Order, repetitions and status
    ordered : (f : Nat) → need n δ ks ≤ f → search f δ (program n ks gs g) ≡ outcome (map g (consistent-models n δ ks gs)) exhausted
    ordered f p = trans (search-draw n f δ _ (λ _ → refl) ks _ _ (λ f δ ρ → tested n gs ρ (g ρ) f δ) p) (with-answers (trans
      (each-kept (satisfies n gs) g (walk n δ ks)) (cong (map g) (trans (cong (select (satisfies n gs)) (walk-fitting n δ ks)) (select-swap _ _ (rows n))))))

    -- The same for every conjunction, a contradictory one too
    short : (f : Nat) → suc f ≤ need n δ ks → search f δ (program n ks gs g) ≡ outcome [] cut
    short f = search-short n f δ _ (λ _ → refl) ks _

    -- Both, for every fuel
    at-every-fuel : (f : Nat) → search f δ (program n ks gs g)
                  ≡ at-fuel {n = need n δ ks} {f} (≤-or-more (need n δ ks) f) (map g (consistent-models n δ ks gs))
    at-every-fuel f = go (≤-or-more (need n δ ks) f)
      where
      go : (c : (need n δ ks ≤ f) ⊎ (suc f ≤ need n δ ks)) → search f δ (program n ks gs g) ≡ at-fuel {n = need n δ ks} {f} c (map g (consistent-models n δ ks gs))
      go (inl p) = ordered f p
      go (inr p) = short f p
